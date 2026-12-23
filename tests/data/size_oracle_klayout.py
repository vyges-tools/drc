# KLayout oracle for SIZE on angled shapes: random merged shapes, Region.sized(d) (default corner mode).
# klayout -b -r size_oracle_klayout.py -rd out=cases.txt -rd seed=1 -rd count=2000   (QT_QPA_PLATFORM=offscreen)
# then: SIZE_ORACLE=cases.txt cargo test -- --ignored size_matches_the_klayout_oracle --nocapture
# 2026-12-23, KLayout 0.30.4: seed 1 (3000) 1482 same, 0 differ; seed 2 (5000) 2521 same, 0 differ; the rest not run by name.
import pya, random
out = globals().get('out', 'cases.txt'); seed = int(globals().get('seed', '1')); count = int(globals().get('count', '2000'))
rnd = random.Random(seed)
def chamfered(x0, y0, w, h):
    c = [rnd.choice([0, 0, rnd.randint(1, min(w, h) // 2)]) for _ in range(4)]
    pts = [(x0 + c[0], y0), (x0 + w - c[1], y0), (x0 + w, y0 + c[1]), (x0 + w, y0 + h - c[2]), (x0 + w - c[2], y0 + h),
           (x0 + c[3], y0 + h), (x0, y0 + h - c[3]), (x0, y0 + c[0])]
    q = []
    for p in pts:
        if not q or q[-1] != p: q.append(p)
    if q[0] == q[-1]: q.pop()
    return q
def shape(span):
    k = rnd.random(); x0, y0 = rnd.randint(0, span), rnd.randint(0, span)
    if k < 0.55:
        return chamfered(x0, y0, rnd.randint(4, span // 2), rnd.randint(4, span // 2))
    if k < 0.75:
        r = rnd.randint(3, span // 4); return [(x0, y0 - r), (x0 + r, y0), (x0, y0 + r), (x0 - r, y0)]
    a, b = rnd.randint(3, span // 3), rnd.randint(3, span // 3)
    return [(x0, y0), (x0 + a, y0), (x0 + a, y0 + b)] if k < 0.9 else [(x0, y0), (x0 + a, y0 + rnd.randint(-b, b)), (x0 + a // 2, y0 + b)]
def ring(c):
    return " ".join(f"{p.x} {p.y}" for p in c.each_point())
with open(out, 'w') as f:
    for case in range(count):
        span = [60, 200, 1000][case % 3]
        reg = pya.Region()
        for _ in range(rnd.randint(1, 4)):
            reg.insert(pya.Polygon([pya.Point(x, y) for x, y in shape(span)]))
        reg.merge()
        d = rnd.choice([-1, 1]) * rnd.randint(1, span // 6)
        f.write(f"case {case} {d}\n")
        for p in reg.each():
            f.write("in " + " ".join(f"{q.x} {q.y}" for q in p.each_point_hull()) + "\n")
            for h in range(p.holes()):
                f.write("inhole " + " ".join(f"{q.x} {q.y}" for q in p.each_point_hole(h)) + "\n")
        for p in reg.sized(d).each():
            f.write("out " + " ".join(f"{q.x} {q.y}" for q in p.each_point_hull()) + "\n")
            for h in range(p.holes()):
                f.write("outhole " + " ".join(f"{q.x} {q.y}" for q in p.each_point_hole(h)) + "\n")
