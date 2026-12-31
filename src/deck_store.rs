//! What the threads of a deck run share: each deck-level layer and each connectivity, made once by the
//! thread that asks first, and dropped after its last reader.
//!
//! The rules of a deck do not depend on each other, only on the layers defined between them. A thread that
//! needs a layer claims it and derives it; one that needs it meanwhile waits. Two threads may wait for each
//! other only where definitions read each other (a layer made from nets it is itself part of), and then the
//! second derives the layer for itself, as one thread alone would ([`Got::Alone`]).
//!
//! Rules that stand together in a deck read the same layers, and would all wait for the first of them. So there
//! are more threads than may work at once, and one that waits gives its place to another.
//!
//! What a layer is worth keeping for is counted from the deck: the rules and the definitions that name it. A
//! layer dropped too early is only derived again, so the count need not see every way a name is read.
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

use crate::deck_eval::{Accumulated, Nets, Value};

/// A deck-level layer by its name, or the nets of so many CONNECT statements.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum Key {
    Layer(String),
    Nets(usize),
}

#[derive(Clone)]
pub(crate) enum Made {
    /// The layer, and the values an ACCUMULATE left beside it.
    Layer(Result<Value, String>, Option<Accumulated>),
    Nets(Arc<Nets>),
}

enum Slot {
    /// By this thread.
    Making(usize),
    Done(Made),
}

/// The answer to a thread that needs something.
pub(crate) enum Got<'s> {
    Made(Made),
    /// Nobody has it: the asker makes it and hands it in.
    Make(Claim<'s>),
    /// Its maker waits for the asker, or is the asker: make it, and keep it to yourself.
    Alone,
}

#[derive(Default)]
struct State {
    slots: HashMap<Key, Slot>,
    /// what each waiting thread waits for
    waits: HashMap<usize, Key>,
    /// readers to come; a key without an entry stays to the end
    uses: HashMap<Key, usize>,
    /// definitions that have read what they read
    settled: HashSet<String>,
    /// how many more threads may work now; `None`: any number
    places: Option<usize>,
}

#[derive(Default)]
pub(crate) struct Store {
    state: Mutex<State>,
    changed: Condvar,
    /// what each definition reads
    reads: HashMap<String, Vec<Key>>,
}

/// The right and the duty to make one thing: handed in with [`Claim::keep`], given up when dropped (an error on
/// the way, a panic), so that nobody waits for ever.
pub(crate) struct Claim<'s> {
    store: &'s Store,
    key: Option<Key>,
}

impl Claim<'_> {
    pub(crate) fn keep(mut self, made: Made) {
        if let Some(k) = self.key.take() {
            self.store.put(k, Some(made));
        }
    }
}

impl Drop for Claim<'_> {
    fn drop(&mut self) {
        if let Some(k) = self.key.take() {
            self.store.put(k, None);
        }
    }
}

/// A thread's place at work, given back also by a rule that panics.
pub(crate) struct Place<'s>(&'s Store);

impl Drop for Place<'_> {
    fn drop(&mut self) {
        self.0.give_place(&mut self.0.lock());
    }
}

impl Store {
    /// `reads`: what each definition reads; `rules`: what each rule reads; `pinned`: what stays to the end;
    /// `places`: how many threads may work at once.
    pub(crate) fn new(reads: HashMap<String, Vec<Key>>, rules: &[Vec<Key>], pinned: &HashSet<Key>, places: usize) -> Store {
        let mut uses: HashMap<Key, usize> = HashMap::new();
        for k in rules.iter().chain(reads.values()).flatten().filter(|k| !pinned.contains(k)) {
            *uses.entry(k.clone()).or_default() += 1;
        }
        Store { state: Mutex::new(State { uses, places: Some(places), ..State::default() }), changed: Condvar::new(), reads }
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        // a panic elsewhere is reported by its own thread; what is stored was complete when stored
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn wait<'g>(&self, st: MutexGuard<'g, State>) -> MutexGuard<'g, State> {
        self.changed.wait(st).unwrap_or_else(PoisonError::into_inner)
    }

    /// A thread begins to work, when there is a place for it, until it drops what it gets.
    pub(crate) fn enter(&self) -> Place<'_> {
        drop(self.take_place(self.lock()));
        Place(self)
    }

    fn take_place<'g>(&self, mut st: MutexGuard<'g, State>) -> MutexGuard<'g, State> {
        while st.places == Some(0) {
            st = self.wait(st);
        }
        st.places = st.places.map(|n| n - 1);
        st
    }

    fn give_place(&self, st: &mut State) {
        if let Some(n) = st.places.as_mut() {
            *n += 1;
            self.changed.notify_all();
        }
    }

    pub(crate) fn get(&self, me: usize, key: &Key) -> Got<'_> {
        let mut st = self.lock();
        let mut waited = false;
        let got = loop {
            let maker = match st.slots.get(key) {
                Some(Slot::Done(m)) => break Got::Made(m.clone()),
                Some(Slot::Making(who)) => *who,
                None => {
                    st.slots.insert(key.clone(), Slot::Making(me));
                    break Got::Make(Claim { store: self, key: Some(key.clone()) });
                }
            };
            // who does the maker wait for, and that one?
            let mut who = maker;
            while who != me {
                match st.waits.get(&who).and_then(|k| st.slots.get(k)) {
                    Some(Slot::Making(next)) => who = *next,
                    _ => break,
                }
            }
            if who == me {
                break Got::Alone;
            }
            if !waited {
                self.give_place(&mut st);
                waited = true;
            }
            st.waits.insert(me, key.clone());
            st = self.wait(st);
            st.waits.remove(&me);
        };
        if waited {
            drop(self.take_place(st));
        }
        got
    }

    fn put(&self, key: Key, made: Option<Made>) {
        let mut dropped = Vec::new();
        let mut st = self.lock();
        let wanted = st.uses.get(&key) != Some(&0);
        if let (Some(m), true) = (made, wanted) {
            st.slots.insert(key.clone(), Slot::Done(m));
            self.settle(&mut st, &key, &mut dropped);
        } else {
            st.slots.remove(&key);
        }
        drop(st);
        self.changed.notify_all();
        // the layers let go are freed here, outside the lock
        drop(dropped);
    }

    /// A rule is done with what it reads.
    pub(crate) fn read(&self, keys: &[Key]) {
        let mut dropped = Vec::new();
        let mut st = self.lock();
        for k in keys {
            self.let_go(&mut st, k, &mut dropped);
        }
        drop(st);
        drop(dropped);
    }

    /// One reader less; after the last one the thing goes, and with it, if it was never made, its own reading.
    fn let_go(&self, st: &mut State, key: &Key, dropped: &mut Vec<Slot>) {
        let mut todo = vec![key.clone()];
        while let Some(k) = todo.pop() {
            let Some(n) = st.uses.get_mut(&k).filter(|n| **n > 0) else { continue };
            *n -= 1;
            if *n > 0 {
                continue;
            }
            if matches!(st.slots.get(&k), Some(Slot::Done(_))) {
                dropped.extend(st.slots.remove(&k));
            }
            self.settled_reads(st, &k, &mut todo);
        }
    }

    /// A definition once made reads no more.
    fn settle(&self, st: &mut State, key: &Key, dropped: &mut Vec<Slot>) {
        let mut reads = Vec::new();
        self.settled_reads(st, key, &mut reads);
        for k in reads {
            self.let_go(st, &k, dropped);
        }
    }

    fn settled_reads(&self, st: &mut State, key: &Key, into: &mut Vec<Key>) {
        if let Key::Layer(n) = key {
            if let Some(r) = self.reads.get(n) {
                if st.settled.insert(n.clone()) {
                    into.extend(r.iter().cloned());
                }
            }
        }
    }

    #[cfg(test)]
    fn held(&self) -> Vec<String> {
        let mut v: Vec<String> = self.lock().slots.keys().map(|k| format!("{k:?}")).collect();
        v.sort();
        v
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn layer(n: &str) -> Key {
        Key::Layer(n.into())
    }

    fn make(s: &Store, me: usize, n: &str) {
        match s.get(me, &layer(n)) {
            Got::Make(c) => c.keep(Made::Layer(Err(n.into()), None)),
            _ => panic!("{n} is there already"),
        }
    }

    /// Rule: a layer goes after the last rule or definition that names it; what a definition reads is let go
    /// when it is made, or when nothing needs it any more.
    #[test]
    fn a_layer_goes_after_its_last_reader() {
        let reads = HashMap::from([("b".to_string(), vec![layer("a")]), ("c".to_string(), vec![layer("b"), layer("a")])]);
        let rules = [vec![layer("a")], vec![layer("b"), layer("p")], vec![layer("c")]];
        let s = Store::new(reads, &rules, &HashSet::from([layer("p")]), 1);
        for n in ["a", "p", "b"] {
            make(&s, 0, n);
        }
        s.read(&rules[0]);
        s.read(&rules[1]);
        assert_eq!(s.held(), ["Layer(\"a\")", "Layer(\"b\")", "Layer(\"p\")"], "c still reads a and b");
        s.read(&rules[2]);
        assert_eq!(s.held(), ["Layer(\"p\")"], "c was never made and is not needed");
        // asked for again all the same: made again, not kept
        make(&s, 0, "a");
        assert_eq!(s.held(), ["Layer(\"p\")"]);
    }

    /// Rule: one thread makes a thing and the others get it; a claim given up passes to the next.
    #[test]
    fn a_thing_is_made_once() {
        let s = Store::default();
        let made = std::sync::atomic::AtomicUsize::new(0);
        drop(s.get(9, &layer("a")));
        std::thread::scope(|sc| {
            for me in 0..8 {
                let (s, made) = (&s, &made);
                sc.spawn(move || match s.get(me, &layer("a")) {
                    Got::Make(c) => {
                        made.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        std::thread::sleep(std::time::Duration::from_millis(20));
                        c.keep(Made::Layer(Err("x".into()), None));
                    }
                    Got::Made(Made::Layer(Err(e), _)) => assert_eq!(e, "x"),
                    _ => panic!("neither made nor to be made"),
                });
            }
        });
        assert_eq!(made.into_inner(), 1);
    }

    /// Rule: a thread that waits gives its place to another, and has one again when it goes on.
    #[test]
    fn a_waiting_thread_gives_up_its_place() {
        let s = Store::new(HashMap::new(), &[], &HashSet::new(), 1);
        let Got::Make(a) = s.get(9, &layer("a")) else { panic!("free") };
        let entered = std::sync::Barrier::new(2);
        std::thread::scope(|sc| {
            sc.spawn(|| {
                let _place = s.enter();
                entered.wait();
                assert!(matches!(s.get(0, &layer("a")), Got::Made(_)));
                assert_eq!(s.lock().places, Some(0));
            });
            entered.wait();
            // the only place: free once the other waits
            let place = s.enter();
            a.keep(Made::Layer(Err("a".into()), None));
            drop(place);
        });
        assert_eq!(s.lock().places, Some(1), "every place is given back");
    }

    /// Rule: two threads whose layers read each other do not wait for each other for ever: one makes the other's
    /// layer for itself.
    #[test]
    fn threads_do_not_wait_in_a_circle() {
        let s = Store::default();
        let both = std::sync::Barrier::new(2);
        let alone = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|sc| {
            for (me, mine, other) in [(0, "a", "b"), (1, "b", "a")] {
                let (s, both, alone) = (&s, &both, &alone);
                sc.spawn(move || {
                    let Got::Make(c) = s.get(me, &layer(mine)) else { panic!("free") };
                    both.wait();
                    if matches!(s.get(me, &layer(other)), Got::Alone) {
                        alone.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    }
                    c.keep(Made::Layer(Err(mine.into()), None));
                });
            }
        });
        assert_eq!(alone.into_inner(), 1);
        assert!(matches!(s.get(0, &layer("a")), Got::Made(_)));
    }
}
