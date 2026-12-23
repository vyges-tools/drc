# Rule-by-rule comparison of deck-check's markers with the results of a script from `vyges-drc deck-to-klayout`.
# Headless:
#   klayout -b -r klayout_compare.py -rd ours=deck.markers.tsv -rd theirs=kl.tsv -rd rules=rules.tsv \
#           -rd prec=STEPS_PER_UM -rd out=compare.tsv
#
# Each side's results for a rule are the union of their bounding boxes, every box grown by one deck step so that
# an edge's box (no area) still counts. A rule agrees when neither union has area outside the other. Only rules
# the script translated are compared. Columns: rule, ours, theirs (result counts), verdict, the area only ours
# covers and only theirs covers (um^2), and one box of the larger difference (um), to look at first.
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


def union(bs):
    r = pya.Region()
    for b in bs:
        r.insert(b.enlarged(1, 1))
    return r.merged()


rows = []
for rule in translated:
    o, t = ours_b.get(rule, []), theirs_b.get(rule, [])
    ro, rt = union(o), union(t)
    only_o, only_t = ro - rt, rt - ro
    ao, at = only_o.area() / prec**2, only_t.area() / prec**2
    if not o and not t:
        verdict = "both-empty"
    elif ao == 0 and at == 0:
        verdict = "agree"
    else:
        verdict = "differ"
    first = ""
    big = only_o if ao >= at else only_t
    if verdict == "differ" and not big.is_empty():
        b = next(iter(big.each_merged())).bbox()
        first = f"{'ours' if ao >= at else 'theirs'} {b.left / prec} {b.bottom / prec} {b.right / prec} {b.top / prec}"
    rows.append((rule, len(o), len(t), verdict, ao, at, first))

with open(out, "w") as f:  # noqa: F821
    for r in rows:
        f.write("\t".join(str(x) for x in r) + "\n")
counts = {}
for r in rows:
    counts[r[3]] = counts.get(r[3], 0) + 1
print("compared", len(rows), "rules:", counts)
