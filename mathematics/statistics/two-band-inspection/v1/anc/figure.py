"""Reconstruct the LaTeX picture in memory. Use --emit to print the source.

The plot is illustrative. limits.py checks the marked inequalities separately
with rationals. No fonts, plotting libraries, input data or TeX engine needed.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
import sys


def risk(k, d):
    s = D("4.1")
    L = D("1.6") - D("0.6") * k
    if not k:
        return (1 + s * L) * (-s * L).exp()
    u, v = (L + k) / 2, (L - k) / 2
    t = (k * d).exp()
    integral = (u * (1 - 1 / t) + v * (t - 1)) / k + (s - d) * (u / t + v * t)
    return (1 + integral) * (-s * L).exp()


def build():
    # Coordinates are in TeX points. One percentage point equals 15 pt.
    lines = [r"% Regenerate with python3 -E -B anc/figure.py --emit",
             r"\begingroup\small\setlength{\unitlength}{1pt}",
             r"\begin{picture}(398,201)",
             r"\put(24,178){\makebox(0,0)[l]{Risk (\%)}}",
             r"\put(197,3){\makebox(0,0){Contrast \(K\)}}"]
    add = lines.append
    for y in range(0, 10, 2):
        add(rf"\put(17,{26 + 15*y}){{\makebox(0,0)[r]{{{y}}}}}")
        if y:
            add(rf"{{\color{{black!18}}\linethickness{{0.25pt}}\put(24,{26+15*y}){{\line(1,0){{346}}}}}}")
    add(r"\put(24,26){\line(1,0){346}}\put(24,26){\line(0,1){135}}")
    for j in range(6):
        x = D(24) + D(346) * j / 5
        add(rf"\put({x},26){{\line(0,-1){{3}}}}")
        add(rf"\put({x},16){{\makebox(0,0){{{D(j) / 5}}}}}")
    add(r"{\color{black!60}\linethickness{0.65pt}\qbezier[130](24,101)(197,101)(370,101)}")
    add(r"\put(376,101){\makebox(0,0)[l]{5\%}}")
    add(r"\put(31,195){\line(1,0){24}}\put(60,195){\makebox(0,0)[l]{All to hit band}}")
    add(r"{\linethickness{0.8pt}\multiput(147,195)(9,0){3}{\line(1,0){6}}}")
    add(r"\put(176,195){\makebox(0,0)[l]{Balanced list}}")
    add(r"{\color{teal}\linethickness{1.35pt}\put(249,195){\line(1,0){24}}}")
    add(r"\put(278,195){\makebox(0,0)[l]{Limited shift}}")

    def point(k, d):
        return 24 + 346*k, 26 + 1500*risk(k, d)

    def xy(x, y):
        return f"({x:.3f},{y:.3f})"

    def segment(a, b, d):
        x1, y1 = point(a, d)
        xm, ym = point((a+b)/2, d)
        x2, y2 = point(b, d)
        cy = 2*ym - (y1+y2)/2
        add(r"\qbezier" + xy(x1, y1) + xy(xm, cy) + xy(x2, y2))

    # Interpolate endpoints and midpoints. Dashes are broken explicitly.
    dstar, kstar = D("1.325746575"), D("0.882378331")
    add(r"{\linethickness{0.55pt}")
    for i in range(100):
        segment(D(i)/100, D(i+1)/100, D("4.1"))
    add(r"}{\linethickness{0.8pt}")
    for i in range(40):
        segment(D(i)/40, (D(i)+D("0.68"))/40 if i < 39 else D(1), D(0))
    add(r"}{\color{teal}\linethickness{1.35pt}")
    for i in range(50):
        segment(D(i)/50, D(i+1)/50, dstar)
    add(r"}")
    for k, d in ((D("0.84"), D("4.1")), (kstar, dstar)):
        add(r"\put" + xy(*point(k, d)) + r"{\circle*{4.5}}")
    assert D("0.075") < risk(D("0.84"), D("4.1")) < D("0.076")
    assert D("0.0456877") < risk(kstar, dstar) < D("0.0456878")
    lines += [r"\end{picture}", r"\endgroup"]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    with localcontext() as ctx:
        ctx.prec = 40
        picture = build()
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.write(picture)
    else:
        path = Path(__file__).resolve().parents[1] / "contrast.tex"
        assert path.read_text(encoding="ascii") == picture
        print("PASS contrast.tex regenerated from the limiting risk formula")
