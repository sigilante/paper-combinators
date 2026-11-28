"""spiral_fig.py: draws Figure 2 of S17 (fig_spiral.tex) from the computed prefixes pi_17(t), pi_17(u).

Run (from ~/Code/ski):  notes/checks/s4/gcert/guard.sh 1000 python3 -I <this dir>/spiral_fig.py
It imports check_sep.py from its own directory for the reducer, the block table and pi_d.

Convention of Barendregt, Endrullis, Klop and Waldmann ("Dance of the Starlings", p. 73): application
nodes are suppressed, a green edge goes to the function part and a blue edge to the argument, S-leaves
are red dots.  Each green edge turns left by THETA and each blue edge right by THETA, and every edge is
R times as long as its parent edge, so a left spine winds inward as a spiral and its teeth are blue
spokes pointing outward.  The tree drawn is pi_17, pruned: a node is expanded only if it lies on the
root's left spine (to depth 16) or on the path to a node where t and u differ; any other subtree is drawn
as a grey circle.  A hole of pi_17 is a small grey square.  The script checks that the drawing, with each
grey circle replaced by the subtree it stands for, is pi_17(t) (resp. pi_17(u)) exactly.
"""
import sys, os, math, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_sep as C

THETA = math.radians(31)
R = 0.905
D = 17
P1 = 'f' * 10 + 'wwww' + 'a'
P2 = 'f' * 14 + 'w' + 'a'
KEEP = {'f' * k for k in range(17)} | {P1[:i] for i in range(len(P1) + 1)} | {P2[:i] for i in range(len(P2) + 1)}


class Fig:
    def __init__(self):
        self.edges, self.leaves, self.holes, self.stubs, self.labels, self.rings = [], [], [], [], [], []
        self.inside = set()   # points drawn at or below a ring
        self.stubval = {}     # T-path of a grey circle -> the pi subtree it stands for


def pt(p):
    return '(%.3f,%.3f)' % p


def step(p, ang, ln):
    return (p[0] + ln * math.cos(ang), p[1] + ln * math.sin(ang))


def draw(F, x, d, path, p, ang, ln):
    """Draw pi_d(x) for the T-node x (at T-path `path`) rooted at point p; the edge into p had direction ang
    and length ln.  Returns the hash-consed pi tree that the drawing denotes."""
    if path.startswith(P1) or path.startswith(P2):
        F.inside.add(p)
    if d <= 0:
        F.holes.append(p)
        return '?'
    if path not in KEEP:
        F.stubs.append(p)
        F.stubval[path] = C.pi(x, d)
        return C.pi(x, d)
    if path in (P1, P2):
        F.rings.append((p, ang, '(i)' if path == P1 else '(ii)'))
    r = C.run(x)
    gl, ga = ln * R, ang + THETA      # green child
    bl, ba = ln * R, ang - THETA      # blue child

    def on(sub):
        return any(P.startswith(path + sub) for P in (P1, P2))

    if r[0] == 'frame':
        f, w = r[1], r[2]
        q = step(p, ga, gl); F.edges.append((p, q, 'treegreen', on('f')))
        a = draw(F, f, d - 1, path + 'f', q, ga, gl)
        q2 = step(p, ba, bl); F.edges.append((p, q2, 'treeblue', on('w')))
        if path in {'f' * k for k in range(16)}:
            F.labels.append((q2, ba, len(path) + 1))
        b = draw(F, w, d - 1, path + 'w', q2, ba, bl)
        return C.pnode(a, b)
    xs = r[1]
    if len(xs) == 0:
        F.leaves.append(p)
        return 'S'
    if len(xs) == 1:
        q = step(p, ga, gl); F.edges.append((p, q, 'treegreen', False)); F.leaves.append(q)
        if p in F.inside:
            F.inside.add(q)
        q2 = step(p, ba, bl); F.edges.append((p, q2, 'treeblue', on('a')))
        a = draw(F, xs[0], d - 1, path + 'a', q2, ba, bl)
        return C.pnode('S', a)
    # S a b = (S a) b: green to the node S a, then green to S and blue to a; blue from the root to b
    q = step(p, ga, gl); F.edges.append((p, q, 'treegreen', on('a')))
    g2l, g2a, b2a = gl * R, ga + THETA, ga - THETA
    qs = step(q, g2a, g2l); F.edges.append((q, qs, 'treegreen', False)); F.leaves.append(qs)
    if p in F.inside:
        F.inside.update((q, qs))
    qa = step(q, b2a, g2l); F.edges.append((q, qa, 'treeblue', on('a')))
    a = draw(F, xs[0], d - 2, path + 'a', qa, b2a, g2l)
    q2 = step(p, ba, bl); F.edges.append((p, q2, 'treeblue', on('b')))
    b = draw(F, xs[1], d - 1, path + 'b', q2, ba, bl)
    return C.pnode(C.pnode('S', a), b)


def picture(F, name):
    out = ['\\begin{tikzpicture}[x=1cm,y=1cm,line cap=round]']
    for (p, q, c, thick) in F.edges:
        out.append('\\draw[%s,line width=%s]%s--%s;' % (c, '1.1pt' if thick else '0.45pt', pt(p), pt(q)))
    for p in F.stubs:
        out.append('\\draw[stubgray,fill=white,line width=0.4pt]%s circle(1.1pt);' % pt(p))
    for p in F.holes:
        out.append('\\fill[stubgray]%s ++(-1.1pt,-1.1pt) rectangle ++(2.2pt,2.2pt);' % pt(p))
    for p in F.leaves:
        out.append('\\fill[treered]%s circle(1.5pt);' % pt(p))
    for (p, ang, tag) in F.rings:
        out.append('\\draw[treehl,line width=0.9pt]%s circle(5pt);' % pt(p))
        out.append('\\node[font=\\scriptsize,text=treehl,inner sep=1pt] at %s {%s};' % (pt(step(p, ang - math.pi / 2, 0.42)), tag))
    for (q, ang, k) in F.labels:
        if k in (1, 2, 4, 8, 11):
            out.append('\\node[font=\\tiny,text=treeblue,inner sep=1pt] at %s {$\\tau_{%d}$};'
                       % (pt(step(q, ang, 0.22)), k))
    out.append('\\end{tikzpicture}')
    return '\n'.join(out)


def term_picture(x, ln=0.75, th=math.radians(35), r=0.82):
    """The term x itself (not its tree) in the same convention, as in the murmuration figures."""
    E, Lv = [], []

    def go(y, p, ang, l):
        if y == 0:
            Lv.append(p); return
        q = step(p, ang + th, l); E.append((p, q, 'treegreen')); go(C.L[y], q, ang + th, l * r)
        q = step(p, ang - th, l); E.append((p, q, 'treeblue')); go(C.Rt[y], q, ang - th, l * r)
    go(x, (0.0, 0.0), math.radians(90), ln)
    out = ['\\begin{tikzpicture}[x=1cm,y=1cm,line width=0.8pt,line cap=round]']
    out += ['\\draw[%s]%s--%s;' % (c, pt(p), pt(q)) for (p, q, c) in E]
    out += ['\\fill[treered]%s circle(1.6pt);' % pt(p) for p in Lv]
    out.append('\\end{tikzpicture}')
    assert len(Lv) == C.SZ[x]
    return '\n'.join(out)


NUM = r'\((-?[0-9.]+),(-?[0-9.]+)\)'


def parse_back(pic):
    """Read an emitted tikzpicture back into a tree: ('app', l, r), 'S', '?' or ('stub', app-path)."""
    P = lambda a, b: (round(float(a), 3), round(float(b), 3))
    E = {}
    for m in re.finditer(r'\\draw\[(treegreen|treeblue),line width=[0-9.]+pt\]' + NUM + '--' + NUM, pic):
        k = 'L' if m.group(1) == 'treegreen' else 'R'
        p, q = P(m.group(2), m.group(3)), P(m.group(4), m.group(5))
        assert k not in E.setdefault(p, {}), ('two edges of one colour from', p)
        E[p][k] = q
    stubs = {P(*m.groups()) for m in re.finditer(r'\\draw\[stubgray[^\]]*\]' + NUM + ' circle', pic)}
    holes = {P(*m.groups()) for m in re.finditer(r'\\fill\[stubgray\]' + NUM + r' \+\+', pic)}
    leaves = {P(*m.groups()) for m in re.finditer(r'\\fill\[treered\]' + NUM + ' circle', pic)}
    targets = {q for e in E.values() for q in e.values()}
    assert (set(E) | stubs | holes | leaves) - targets == {(0.0, 0.0)}   # one root, every other point has a parent

    def tree(p, path):
        kinds = [p in E, p in stubs, p in holes, p in leaves]
        assert sum(kinds) == 1, (p, kinds)
        if p in E:
            assert set(E[p]) == {'L', 'R'}, p
            return ('app', tree(E[p]['L'], path + 'L'), tree(E[p]['R'], path + 'R'))
        if p in stubs:
            return ('stub', path)
        return '?' if p in holes else 'S'
    return tree((0.0, 0.0), '')


def pruning_of(Dr, P, stubs):
    """Dr is a pruning of the hash-consed prefix P; collect the subtree of P under each stub."""
    if Dr[0] == 'stub':
        stubs[Dr[1]] = P
        return True
    if Dr in ('S', '?'):
        return Dr == P
    return P not in ('S', '?') and pruning_of(Dr[1], C.PN[P][0], stubs) and pruning_of(Dr[2], C.PN[P][1], stubs)


def main():
    t = C.parse('S (S (S S)) (S S) (S S) S S')
    u = C.parse('S (S (S S)) (S S) (S S (S S (S S S))) S')
    pics, shapes = [], []
    for x, name in ((t, 't'), (u, 'u')):
        F = Fig()
        v = draw(F, x, D, '', (0.0, 0.0), math.radians(90), 1.3)
        assert v == C.pi(x, D), name          # the drawing denotes pi_17 exactly
        pics.append(picture(F, name))
        shapes.append(F)
        print('%s: %d edges, %d S-leaves, %d holes, %d pruned subtrees, %d rings'
              % (name, len(F.edges), len(F.leaves), len(F.holes), len(F.stubs), len(F.rings)))
    Ft, Fu = shapes
    # the two drawings coincide except inside the two rings
    assert Ft.rings == Fu.rings and len(Ft.rings) == 2
    assert Ft.stubval == Fu.stubval      # every grey circle stands for the same subtree on both sides
    out = lambda F, xs, key: sorted(x for x in xs if key(x) not in F.inside)
    assert out(Ft, Ft.edges, lambda e: e[0]) == out(Fu, Fu.edges, lambda e: e[0])
    assert out(Ft, Ft.stubs, lambda p: p) == out(Fu, Fu.stubs, lambda p: p)
    assert out(Ft, Ft.leaves, lambda p: p) == out(Fu, Fu.leaves, lambda p: p)
    assert out(Ft, Ft.holes, lambda p: p) == out(Fu, Fu.holes, lambda p: p)
    print('the drawings of pi_17(t) and pi_17(u) coincide outside the two rings')
    for (r, a, tag) in Ft.rings:
        print('ring', tag, 'at', pt(r))
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'fig_spiral.tex'), 'w') as fh:
        fh.write('%% generated by spiral_fig.py; do not edit\n')
        fh.write('\\begin{minipage}[b]{0.49\\textwidth}\\centering\n%s\n\n$\\pi_{17}(t)$\n\\end{minipage}\\hfill\n' % pics[0])
        fh.write('\\begin{minipage}[b]{0.49\\textwidth}\\centering\n%s\n\n$\\pi_{17}(u)$\n\\end{minipage}\n' % pics[1])
    print('wrote fig_spiral.tex')
    with open(os.path.join(here, 'fig_terms.tex'), 'w') as fh:
        fh.write('%% generated by spiral_fig.py; do not edit\n')
        fh.write('\\begin{minipage}[b]{0.49\\textwidth}\\centering\n%s\n\n$t$\n\\end{minipage}\\hfill\n' % term_picture(t))
        fh.write('\\begin{minipage}[b]{0.49\\textwidth}\\centering\n%s\n\n$u$\n\\end{minipage}\n' % term_picture(u))
    print('wrote fig_terms.tex')

    # read the emitted file back: each picture is a pruning of pi_17, and the grey circles stand for equal subtrees
    pics_back = re.findall(r'\\begin\{tikzpicture\}(.*?)\\end\{tikzpicture\}', open(os.path.join(here, 'fig_spiral.tex')).read(), re.S)
    assert len(pics_back) == 2
    sub = []
    for pic, x in zip(pics_back, (t, u)):
        s = {}
        assert pruning_of(parse_back(pic), C.pi(x, D), s)
        sub.append(s)
    assert sub[0] == sub[1] and len(sub[0]) == 18
    print('fig_spiral.tex parsed back: both pictures are prunings of pi_17; the 18 grey circles stand for equal subtrees')


if __name__ == '__main__':
    main()
