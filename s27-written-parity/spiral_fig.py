"""spiral_fig.py: draws Figure 1 of S27 (fig_spiral.tex), the reader of Example 7 on its tape for n = 5 and n = 6.

Run (from ~/Code/ski):  notes/checks/s4/gcert/guard.sh 1000 python3 -I <this dir>/spiral_fig.py
It imports check_feedback.py from its own directory for the terms and the two reducers.

Convention of Barendregt, Endrullis, Klop and Waldmann ("Dance of the Starlings", p. 73): application nodes are
suppressed, a green edge goes to the function part and a blue edge to the argument, S-leaves are red dots.  The term
R t_0 is drawn before any head step, without its tail; K is an open square.  Its blue right spine is the tape: each
blue edge of the spine turns right by TURN and is RHO times as long as the one before, so the tape winds inward; the
green edge at t_i leads out to the cell.  Over it lie the arrivals of the head in the read of e, as arrows between the
nodes t_i, with the number of head steps between them.

Checks: the emitted file is parsed back and gives the term R t_0 exactly; the arrivals and step counts drawn are those of
trace() and plain() of check_feedback.py; the step numbers of the caption are asserted.
"""
import math
import os
import re
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
import check_feedback as C

TURN, RHO, L0 = math.radians(18.5), 0.955, 0.77     # the spine
TOOTH, TL = math.radians(62), 0.50                # the green edge to a cell
TH, RC = math.radians(33), 0.74                   # inside a cell
CAPTION = {5: (87, 98), 6: (117, 133)}            # head steps at which the read of e begins and ends, as printed


def pt(p):
    return '(%.3f,%.3f)' % p


def step(p, a, l):
    return (p[0] + l * math.cos(a), p[1] + l * math.sin(a))


class Fig:
    def __init__(self):
        self.edges, self.dots, self.marker, self.nodes, self.cells = [], [], None, [], []


def small(F, t, p, a, l, pts):
    """a subterm away from the spine, rooted at p; the edge into p had direction a"""
    pts.append(p)
    if t == C.S:
        F.dots.append(p)
        return
    for k, da in ((0, TH), (1, -TH)):
        q = step(p, a + da, l)
        F.edges.append((p, q, k, False))
        small(F, t[k], q, a + da, l * RC, pts)


def draw(cells):
    F = Fig()
    p, a, l = (0.0, 0.0), math.radians(90), L0
    t = 'K'
    for c in reversed(cells):
        t = (c, t)
    q = step(p, a + TOOTH, l * 0.62)
    F.edges.append((p, q, 0, False))
    pts = []
    small(F, C.R, q, a + TOOTH, l * 0.40, pts)
    F.reader = (p, a + TOOTH, pts)
    a -= TURN
    q = step(p, a, l)
    F.edges.append((p, q, 1, True))
    p = q
    for i, c in enumerate(cells):
        F.nodes.append((p, a))
        g = a + TOOTH
        q = step(p, g, l * TL)
        F.edges.append((p, q, 0, False))
        pts = []
        small(F, c, q, g, l * 0.30, pts)
        F.cells.append((p, g, pts))
        l *= RHO
        a -= TURN
        q = step(p, a, l)
        F.edges.append((p, q, 1, True))
        p = q
    F.nodes.append((p, a))
    F.marker = p
    return F, (C.R, t)


def beyond(p, g, pts, gap):
    """a point in direction g from p, just beyond all of pts"""
    r = max((x - p[0]) * math.cos(g) + (y - p[1]) * math.sin(g) for x, y in pts)
    return step(p, g, r + gap)


def picture(F, letters, arr, steps):
    out = ['\\begin{tikzpicture}[x=1cm,y=1cm,line cap=round]']
    for p, q, k, spine in F.edges:
        out.append('\\draw[%s,line width=%s]%s--%s;' % (('treegreen', 'treeblue')[k], '1.3pt' if spine else '0.45pt', pt(p), pt(q)))
    for p in F.dots:
        out.append('\\fill[treered]%s circle(0.85pt);' % pt(p))
    out.append('\\draw[treered,fill=white,line width=0.7pt]%s ++(-1.9pt,-1.9pt) rectangle ++(3.8pt,3.8pt);' % pt(F.marker))
    p, g, pts = F.reader
    out.append('\\node[font=\\scriptsize] at %s {$R$};' % pt(beyond(p, g, pts, 0.17)))
    for i, (p, g, pts) in enumerate(F.cells):
        first = i == 0
        out.append('\\node[font=\\%s%s] at %s {$%s$};' % ('small' if first else 'scriptsize', ',draw=treehl,line width=0.9pt,inner sep=1.6pt' if first else ',inner sep=0.5pt',
                                                          pt(beyond(p, g, pts, 0.29 if first else 0.15)), letters[i]))
    n = len(F.cells)
    # arrival nodes: black rings
    for j in sorted(set(arr)):
        out.append('\\draw[black,fill=white,line width=0.7pt]%s circle(1.7pt);' % pt(F.nodes[j][0]) if j < n else '% the marker')
    for (i, j), s in zip(zip(arr, arr[1:]), steps):
        p, q = F.nodes[i][0], F.nodes[j][0]
        long_ = abs(i - j) > 1
        bend = ('bend right=9' if len(arr) == 3 else 'bend left=34' if j == 0 else 'bend left=14') if long_ else 'bend right=55'
        out.append('\\draw[black,dashed,line width=0.8pt,-{Stealth[length=4.5pt]},shorten >=2.6pt,shorten <=2.6pt]%s to[%s] node[font=\\scriptsize,inner sep=1pt,fill=white,%s]{%d} %s;'
                   % (pt(p), bend, 'pos=0.5' if long_ else 'pos=0.5,below=1.2pt,fill=none', s, pt(q)))
    out.append('\\end{tikzpicture}')
    return '\n'.join(out)


NUM = r'\((-?[0-9.]+),(-?[0-9.]+)\)'


def parse_back(pic):
    P = lambda a, b: (round(float(a), 3), round(float(b), 3))
    E = {}
    for m in re.finditer(r'\\draw\[(treegreen|treeblue),line width=[0-9.]+pt\]' + NUM + '--' + NUM, pic):
        k = int(m.group(1) == 'treeblue')
        p = P(m.group(2), m.group(3))
        assert k not in E.setdefault(p, {}), ('two edges of one colour from', p)
        E[p][k] = P(m.group(4), m.group(5))
    dots = {P(*m.groups()) for m in re.finditer(r'\\fill\[treered\]' + NUM + ' circle', pic)}
    mark = {P(*m.groups()) for m in re.finditer(r'\\draw\[treered,fill=white[^\]]*\]' + NUM, pic)}
    assert (set(E) | dots | mark) - {q for x in E.values() for q in x.values()} == {(0.0, 0.0)}

    def tree(p):
        assert (p in E) + (p in dots) + (p in mark) == 1, p
        return (tree(E[p][0]), tree(E[p][1])) if p in E else C.S if p in dots else 'K'
    return tree((0.0, 0.0))


def main():
    X = C.JUMP
    pics, terms = [], []
    for n in (5, 6):
        head, k = n % 2 == 0, (n - 1) // 2
        w = C.word(X, X, head, k)
        letters = (['X', 'S'] if head else []) + ['\\beta', '\\beta', 'X', 'S', 'X', 'S'] * k + ['e']
        assert [{'X': X, 'S': C.S, '\\beta': C.b, 'e': C.e}[x] for x in letters] == w + [C.e]
        F, t = draw(w + [C.e])
        tr = C.trace(w, C.e)
        arr = [x for x in tr if x != 'S']
        steps, c = [], 0
        for x in tr[1:]:
            c = c + 1 if x == 'S' else (steps.append(c), 0)[1]
        reads = C.plain(w + [C.e])                        # [(gap, arrivals)]; the first entry is the 18 steps to t_0
        a = sum(g for g, _ in reads[:-1])
        assert [len(w)] + reads[-1][1] == arr and reads[-1][0] == sum(steps)
        print('n = %d: %d cells before e, arrivals %s, steps between them %s, read of e from step %d to step %d' % (n, len(w), arr, steps, a, a + sum(steps)))
        assert CAPTION[n] == (a, a + sum(steps)), 'caption'
        pics.append(picture(F, letters, arr, steps))
        terms.append(t)
    here = os.path.dirname(os.path.abspath(__file__))
    f = os.path.join(here, 'fig_spiral.tex')
    with open(f, 'w') as fh:
        fh.write('%% generated by spiral_fig.py; do not edit\n')
        fh.write('\\begin{minipage}[b]{0.49\\textwidth}\\centering\n%s\n\n$n=5$\n\\end{minipage}\\hfill\n' % pics[0])
        fh.write('\\begin{minipage}[b]{0.49\\textwidth}\\centering\n%s\n\n$n=6$\n\\end{minipage}\n' % pics[1])
    back = re.findall(r'\\begin\{tikzpicture\}(.*?)\\end\{tikzpicture\}', open(f).read(), re.S)
    assert [parse_back(x) for x in back] == terms
    print('wrote fig_spiral.tex; parsed back, the two drawings are the terms R t_0, with %s occurrences of S' % [C.pp(t).count('S') for t in terms])


if __name__ == '__main__':
    main()
