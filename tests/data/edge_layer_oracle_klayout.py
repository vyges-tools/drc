# Compares the deck evaluator's EXT / INT / ENC verdicts on an edge layer (cases written by the ignored test
# `deck_eval::tests::write_edge_layer_klayout_cases`) with KLayout's Edges checks on the same edges. Headless:
#   klayout -b -r edge_layer_oracle_klayout.py -rd input=cases.txt
# Ours: edges directed with the solid on the left; KLayout: inside on the right, so each edge is reversed.
#   EXT  X < d            X.space_check(d)                 Euclidian
#   INT  X < d            X.width_check(d)                 Euclidian
#   EXTP X < d OPPOSITE   X.space_check(d, Projection)
#   INTP X < d OPPOSITE   X.width_check(d, Projection)
#   SEP  EXT X B < d      X.separation_check(B.edges(), d)
#   ENC  ENC X B < d ABUT<90   X.inside_check(B.edges(), d)   (X enclosed by B)
# The verdict compared per check is whether any pair is found.
import pya

E, P = pya.Edges.Euclidian, pya.Edges.Projection
cases, cur = [], None
for line in open(input):  # noqa: F821
    w = line.split()
    if not w:
        continue
    if w[0] == "case":
        cur = {"n": w[1], "d": int(w[2]), "der": " ".join(w[3:]), "A": [], "B": [], "X": [], "checks": {}}
        cases.append(cur)
    elif w[0] in ("A", "B", "X"):
        cur[w[0]].append([int(v) for v in w[1:5]])
    elif w[0] == "check":
        cur["checks"][w[1]] = None if w[2] == "refused" else int(w[2])


def kl(c, name):
    x = pya.Edges()
    for a in c["X"]:
        x.insert(pya.Edge(a[2], a[3], a[0], a[1]))
    b = pya.Region()
    for r in c["B"]:
        b.insert(pya.Box(r[0], r[1], r[2], r[3]))
    b.merge()
    d = c["d"]
    if name == "EXT":
        return x.space_check(d, False, E)
    if name == "INT":
        return x.width_check(d, False, E)
    if name == "EXTP":
        return x.space_check(d, False, P)
    if name == "INTP":
        return x.width_check(d, False, P)
    if name == "SEP":
        return x.separation_check(b.edges(), d, False, E)
    if name == "ENC":
        return x.inside_check(b.edges(), d, False, E)


stats, shown = {}, 0
for c in cases:
    for name, ours in c["checks"].items():
        s = stats.setdefault(name, {"refused": 0, "n": 0, "agree": 0, "ours_only": 0, "kl_only": 0})
        if ours is None:
            s["refused"] += 1
            continue
        s["n"] += 1
        k = kl(c, name).count()
        if (ours > 0) == (k > 0):
            s["agree"] += 1
            continue
        s["ours_only" if ours > 0 else "kl_only"] += 1
        if ours == 0:
            # why KLayout found a pair ours does not: every KLayout pair at distance 0 (a touch, which ours keeps
            # only under ABUT / SINGULAR), or every pair's middle in the material ours tests (SEP: inside B; ENC:
            # outside B), which KLayout's Edges checks cannot see
            pairs = list(kl(c, name).each())
            b2 = pya.Region()
            for r in c["B"]:
                b2.insert(pya.Box(2 * r[0], 2 * r[1], 2 * r[2], 2 * r[3]))
            b2.merge()

            def mid_in_b(ep):
                # doubled coordinates: the centre of the pair, and the middle of its two nearest end points (a
                # corner pair's closest approach)
                f, g = ep.first, ep.second
                ends = [(p, q) for p in (f.p1, f.p2) for q in (g.p1, g.p2)]
                p, q = min(ends, key=lambda e: (e[0].x - e[1].x) ** 2 + (e[0].y - e[1].y) ** 2)
                pts = [((f.p1.x + f.p2.x + g.p1.x + g.p2.x) // 2, (f.p1.y + f.p2.y + g.p1.y + g.p2.y) // 2), (p.x + q.x, p.y + q.y)]
                return any(not (pya.Region(pya.Box(mx - 1, my - 1, mx + 1, my + 1)) & b2).is_empty() for mx, my in pts)

            if all(ep.distance() == 0 for ep in pairs):
                why = "touch"
            elif name == "SEP" and all(ep.distance() == 0 or mid_in_b(ep) for ep in pairs):
                why = "material"
            elif name == "ENC" and all(ep.distance() == 0 or not mid_in_b(ep) for ep in pairs):
                why = "material"
            else:
                why = "other"
            s[why] = s.get(why, 0) + 1
            if why != "other":
                continue
        if shown < 30:
            shown += 1
            print("DIFF other case %s %s d=%d X=%s ours=%d klayout=%d" % (c["n"], name, c["d"], c["der"], ours, k))
            for t in ("A", "B", "X"):
                for v in c[t]:
                    print("   %s %s" % (t, v))
            for ep in kl(c, name).each():
                print("   kl", ep)
for name, s in stats.items():
    print("%-5s compared %5d refused %5d agree %5d ours-only %d klayout-only %d (touch %d, material %d, other %d)"
          % (name, s["n"], s["refused"], s["agree"], s["ours_only"], s["kl_only"], s.get("touch", 0), s.get("material", 0), s.get("other", 0)))
