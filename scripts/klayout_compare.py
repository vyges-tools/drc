# Rule-by-rule comparison of deck-check's markers with the results of a script from `vyges-drc deck-to-klayout`.
# Headless:
#   klayout -b -r klayout_compare.py -rd ours=deck.markers.tsv -rd theirs=kl.tsv -rd rules=rules.tsv \
#           -rd prec=STEPS_PER_UM -rd out=compare.tsv [-rd ran=deck.tsv]
#
# Results are compared by place, not by shape: the two tools draw one violation differently (a corner gap is one
# pair of whole edges in deck-check, two pairs cut to the part within the distance in KLayout). A result is
# matched when its bounding box, grown by one deck step, touches one of the other side's; a rule agrees when every
# result on both sides is matched. Only rules the script translated are compared; with `ran` (deck-check's
# summary), a rule deck-check did not run is reported as such, not as a result of none. Columns: rule, ours, theirs
# (result counts), verdict, unmatched ours, unmatched theirs, and one unmatched box (um), to look at first.
import pya

prec = int(prec)  # noqa: F821


def boxes(path, cols):
    got = {}
    done = False
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        if w == ["DONE"]:
            done = True
            continue
        if len(w) <= max(cols):
            continue
        try:
            x0, y0, x1, y1 = (int(round(float(w[c]) * prec)) for c in cols[1:])
        except ValueError:
            continue
        got.setdefault(w[cols[0]], []).append(pya.Box(x0, y0, x1, y1))
    return got, done


ours_b, _ = boxes(ours, (0, 3, 4, 5, 6))  # noqa: F821  rule kept kind x0 y0 x1 y1 value
theirs_b, finished = boxes(theirs, (0, 1, 2, 3, 4))  # noqa: F821
if not finished:
    raise SystemExit("the KLayout results have no DONE line: the script did not finish")
translated = [w[0] for w in (l.rstrip("\n").split("\t") for l in open(rules)) if len(w) > 1 and w[1] == "translated"]  # noqa: F821


def unmatched(mine, other):
    """The results of `mine` that touch no result of `other` (boxes, each grown by one step)."""
    r = pya.Region()
    for b in other:
        r.insert(b.enlarged(1, 1))
    return [b for b in mine if r.interacting(pya.Region(b.enlarged(1, 1))).is_empty()]


not_run = set()
try:
    for line in open(ran):  # noqa: F821
        w = line.rstrip("\n").split("\t")
        if len(w) > 1 and w[1] == "NOT RUN":
            not_run.add(w[0])
except NameError:
    pass

rows = []
for rule in translated:
    o, t = ours_b.get(rule, []), theirs_b.get(rule, [])
    if rule in not_run:
        rows.append((rule, "-", len(t), "ours-not-run", "-", "-", ""))
        continue
    uo, ut = unmatched(o, t), unmatched(t, o)
    if not o and not t:
        verdict = "both-empty"
    elif not uo and not ut:
        verdict = "agree"
    else:
        verdict = "differ"
    first = ""
    if uo or ut:
        side, b = ("ours", uo[0]) if uo else ("theirs", ut[0])
        first = f"{side} {b.left / prec} {b.bottom / prec} {b.right / prec} {b.top / prec}"
    rows.append((rule, len(o), len(t), verdict, len(uo), len(ut), first))

with open(out, "w") as f:  # noqa: F821
    for r in rows:
        f.write("\t".join(str(x) for x in r) + "\n")
counts = {}
for r in rows:
    counts[r[3]] = counts.get(r[3], 0) + 1
print("compared", len(rows), "rules:", counts)
