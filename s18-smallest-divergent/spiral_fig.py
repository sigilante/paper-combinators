"""spiral_fig.py: draws Figure 1 of S18 (fig_spiral.tex): the terms x_0, x_1, x_2, x_3 of the run of B.

Run (from ~/Code/ski):  notes/checks/s4/gcert/guard.sh 1000 python3 -I <this dir>/spiral_fig.py
It imports check_wb.py from its own directory for the hash-consed terms and the definitions of a and x_j.

Convention of Barendregt, Endrullis, Klop and Waldmann ("Dance of the Starlings", p. 73), as in S17: application
nodes are suppressed, a green edge goes to the function part and a blue edge to the argument, S-leaves are red
dots.  Each green edge turns left by THETA and each blue edge right by THETA, and every edge is R times as long
as its parent edge, so a left spine winds inward and its arguments point outward.  All four panels use one scale.
In x_j the two occurrences of x_{j-1} (of a, for j = 0) are drawn with thick edges, and an orange ring marks the
root of each.  The script reads the emitted file back and checks that each picture is the term x_j exactly, that
the generator occurs exactly twice in x_j, and that the two rings sit at the roots of the two occurrences.
"""
import sys, os, math, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_wb as C

THETA = math.radians(36)
R = 0.80
J = 4


def occurrences(t, g, path='', out=None):
    """the paths (over L, R) of the occurrences of g in t."""
    if out is None:
        out = []
    if t == g:
        out.append(path)
    elif t > 2:
        occurrences(C.L[t], g, path + 'L', out)
        occurrences(C.Rt[t], g, path + 'R', out)
    return out


def step(p, ang, ln):
    return (p[0] + ln * math.cos(ang), p[1] + ln * math.sin(ang))


def layout(t, hl):
    """edges (p, q, colour, thick), leaves, rings for the term t; hl = paths of highlighted subterms."""
    E, Lv, Rg = [], [], []

    def go(y, path, p, ang, ln, thick):
        if path in hl:
            thick = True
            Rg.append(p)
        if y == C.S:
            Lv.append(p)
            return
        ga, ba = ang + THETA, ang - THETA
        q = step(p, ga, ln); E.append((p, q, 'treegreen', thick)); go(C.L[y], path + 'L', q, ga, ln * R, thick)
        q = step(p, ba, ln); E.append((p, q, 'treeblue', thick)); go(C.Rt[y], path + 'R', q, ba, ln * R, thick)
    go(t, '', (0.0, 0.0), math.radians(90), 1.0, False)
    return E, Lv, Rg


def pt(p, s):
    return '(%.3f,%.3f)' % (p[0] * s, p[1] * s)


def picture(E, Lv, Rg, s):
    out = ['\\begin{tikzpicture}[x=1cm,y=1cm,line cap=round]']
    for (p, q, col, thick) in E:
        out.append('\\draw[%s,line width=%s]%s--%s;' % (col, '0.9pt' if thick else '0.35pt', pt(p, s), pt(q, s)))
    for p in Lv:
        out.append('\\fill[treered]%s circle(0.9pt);' % pt(p, s))
    for p in Rg:
        out.append('\\draw[treehl,line width=0.7pt]%s circle(2.6pt);' % pt(p, s))
    out.append('\\end{tikzpicture}')
    return '\n'.join(out)


NUM = r'\((-?[0-9.]+),(-?[0-9.]+)\)'


def parse_back(pic):
    """read an emitted picture back: (tree over 'S' and ('@', l, r), {point: path}, ring points)."""
    P = lambda a, b: (round(float(a), 3), round(float(b), 3))
    E = {}
    for m in re.finditer(r'\\draw\[(treegreen|treeblue),line width=[0-9.]+pt\]' + NUM + '--' + NUM, pic):
        k = 'L' if m.group(1) == 'treegreen' else 'R'
        p, q = P(m.group(2), m.group(3)), P(m.group(4), m.group(5))
        assert k not in E.setdefault(p, {}), ('two edges of one colour from', p)
        E[p][k] = q
    leaves = [P(*m.groups()) for m in re.finditer(r'\\fill\[treered\]' + NUM + ' circle', pic)]
    rings = [P(*m.groups()) for m in re.finditer(r'\\draw\[treehl[^\]]*\]' + NUM + ' circle', pic)]
    assert len(set(leaves)) == len(leaves), 'two leaves drawn at one point'
    targets = [q for e in E.values() for q in e.values()]
    assert len(set(targets)) == len(targets), 'two edges end at one point'
    assert (set(E) | set(leaves)) - set(targets) == {(0.0, 0.0)}
    where = {}

    def tree(p, path):
        where[p] = path
        if p in E:
            assert set(E[p]) == {'L', 'R'} and p not in leaves
            return ('@', tree(E[p]['L'], path + 'L'), tree(E[p]['R'], path + 'R'))
        assert p in leaves
        return 'S'
    return tree((0.0, 0.0), ''), where, rings


def as_tree(t):
    return 'S' if t == C.S else ('@', as_tree(C.L[t]), as_tree(C.Rt[t]))


def main():
    gens = [C.a] + [C.x(j) for j in range(J - 1)]
    terms = [C.x(j) for j in range(J)]
    lays = []
    for t, g in zip(terms, gens):
        occ = occurrences(t, g)
        assert len(occ) == 2, (len(occ))
        lays.append((layout(t, set(occ)), occ))
    xs = [p[0] for (E, Lv, Rg), _ in lays for e in E for p in e[:2]]
    ys = [p[1] for (E, Lv, Rg), _ in lays for e in E for p in e[:2]]
    width = max(max(p[0] for e in E for p in e[:2]) - min(p[0] for e in E for p in e[:2]) for (E, _, _), _ in lays)
    s = 3.0 / width                      # one scale for all panels: the widest is 3 cm
    pics = [picture(E, Lv, Rg, s) for (E, Lv, Rg), _ in lays]
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'fig_spiral.tex'), 'w') as fh:
        fh.write('%% generated by spiral_fig.py; do not edit\n')
        for j, pic in enumerate(pics):
            fh.write('\\begin{minipage}[b]{0.24\\textwidth}\\centering\n%s\n\n$x_{%d}$\n\\end{minipage}%s\n'
                     % (pic, j, '\\hfill' if j < J - 1 else ''))
    back = re.findall(r'\\begin\{tikzpicture\}(.*?)\\end\{tikzpicture\}',
                      open(os.path.join(here, 'fig_spiral.tex')).read(), re.S)
    assert len(back) == J
    for j, (pic, t, g, (_, occ)) in enumerate(zip(back, terms, gens, lays)):
        tr, where, rings = parse_back(pic)
        assert tr == as_tree(t), j
        assert sorted(where[r] for r in rings) == sorted(occ), j
        print('x_%d: size %d, %d leaves drawn, two occurrences of %s at %s'
              % (j, C.SZ[t], C.SZ[t], 'a' if j == 0 else 'x_%d' % (j - 1), ', '.join(occ)))
    print('wrote fig_spiral.tex (scale %.3f); read back: each picture is x_j exactly, rings at both occurrences' % s)


if __name__ == '__main__':
    main()
