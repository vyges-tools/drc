# Compares the any-angle EXT/INT/ENC verdicts (written by the ignored test
# `any_measure::klayout_cases::write_klayout_cases`) with KLayout's region checks. Headless:
#   klayout -b -r measure_oracle_klayout.py -rd input=cases.txt
#
# Per case and check, the verdict compared is whether any pair is found under the limit.
#   space / width        Euclidian metric, edges under 90 degrees, KLayout's shielding on (shielded) and
#                        off (transparent)
#   space_proj / width_proj   Projection metric (ours: OPPOSITE, square across)
#   enc                  I.enclosed_check(B, d): the inner layer (A AND B) within B
# Ours measures EXT through what lies between and leaves out an INT pair whose midpoint lies in a gap, which is
# close to KLayout's shielding but not the same rule; both columns are counted.
import pya

path = input  # noqa: F821  (set by -rd input=...)


def poly(words):
    return [pya.Point(int(x), int(y)) for x, y in (w.split(",") for w in words)]


def region(polys):
    r = pya.Region()
    for hull, holes in polys:
        p = pya.Polygon(poly(hull))
        for h in holes:
            p.insert_hole(poly(h))
        r.insert(p)
    return r


cases = []
cur = None
for line in open(path):
    w = line.split()
    if not w:
        continue
    if w[0] == "case":
        cur = {"n": w[1], "d": int(w[2]), "A": [], "B": [], "I": [], "checks": {}}
        cases.append(cur)
    elif w[0] in ("A", "B", "I"):
        cur[w[0]].append([w[1:], []])
    elif w[0] in ("AH", "BH", "IH"):
        cur[w[0][0]][-1][1].append(w[1:])
    elif w[0] == "check":
        cur["checks"][w[1]] = None if w[2] == "refused" else (int(w[2]), int(w[3]))

E, P = pya.Region.Euclidian, pya.Region.Projection


def klayout(c, name, shielded):
    a, b, i, d = region(c["A"]), region(c["B"]), region(c["I"]), c["d"]
    if name == "space":
        return a.space_check(d, False, E, 90, None, None, shielded)
    if name == "width":
        return a.width_check(d, False, E, 90, None, None, shielded)
    if name == "space_proj":
        return a.space_check(d, False, P, 90, None, None, shielded)
    if name == "width_proj":
        return a.width_check(d, False, P, 90, None, None, shielded)
    if name == "enc":
        return i.enclosed_check(b, d, False, E, 90, None, None, shielded)


stats = {}
shown = 0
for c in cases:
    for name, ours in c["checks"].items():
        s = stats.setdefault(name, {"refused": 0, "agree_sh": 0, "agree_tr": 0, "n": 0, "ours_only": 0, "kl_only": 0})
        if ours is None:
            s["refused"] += 1
            continue
        s["n"] += 1
        sh = klayout(c, name, True).count()
        tr = klayout(c, name, False).count()
        o = ours[0] > 0
        s["agree_sh"] += o == (sh > 0)
        s["agree_tr"] += o == (tr > 0)
        if o != (sh > 0) and o != (tr > 0):
            if o:
                s["ours_only"] += 1
            else:
                s["kl_only"] += 1
            if shown < 25:
                shown += 1
                print("DIFF case %s %s d=%d ours=%s (touch %d) klayout shielded=%d transparent=%d"
                      % (c["n"], name, c["d"], ours[0], ours[1], sh, tr))
                for k in ("A", "B", "I"):
                    for hull, holes in c[k]:
                        print("   %s %s %s" % (k, " ".join(hull), holes))
                for ep in klayout(c, name, False).each():
                    print("   kl", ep)
for name, s in stats.items():
    print("%-11s compared %5d refused %4d  agree(shielded) %5d  agree(transparent) %5d  ours-only %d  klayout-only %d"
          % (name, s["n"], s["refused"], s["agree_sh"], s["agree_tr"], s["ours_only"], s["kl_only"]))
