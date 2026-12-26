"""Render the print verification record using the files in the public repository."""
from pathlib import Path
import sys, re
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from matplotlib import get_data_path
fonts=Path(get_data_path())/'fonts'/'ttf'
for face,source in [('Paper','STIXGeneral.ttf'),('Head','DejaVuSans-Bold.ttf'),('Mono','DejaVuSansMono.ttf')]:
    pdfmetrics.registerFont(TTFont(face,str(fonts/source)))

folder=Path(sys.argv[1])
logs=folder/"audit"
def text(path):
    return (logs/path).read_text(encoding='utf8')

stamp=text("residuals.txt")
digest=re.search(r"Position digest ([a-f0-9]{64})",stamp)[1]
if not text("replay.txt").strip().endswith("15015 256000000 matched 155771 "+digest):
    raise ArithmeticError("Replay digest or count")
if '155771' not in stamp or '77' not in text("low.txt"):
    raise ArithmeticError("Counts")
if '33303' not in text('constants.txt'):
    raise ArithmeticError("Interval coverage")
if sum(int(row.split()[4]) for row in text('crosscheck.txt').splitlines()[1:])!=45626:
    raise ArithmeticError("Cross-check coverage")
if sum("Classical.choice" in line for line in text("lean-windows.txt").splitlines())<8:
    raise ArithmeticError("Lean audit")
W,H=442,143
c=Canvas('verification-strip.pdf',pagesize=(W,H),invariant=1,initialFontName="Paper")
c.setTitle("Numerical record for the signed-square bounds")
def put(x,y,t,font="Paper",size=10,color="#151C22"):
    c.setFillColor(HexColor(color))
    c.setFont(font,size)
    if x+c.stringWidth(t,font,size)>W: raise ValueError(t)
    c.drawString(x,y,t)
def rule(y,heavy=False):
    c.setStrokeColor(HexColor("#2D465C" if heavy else "#AFBEC6"))
    c.setLineWidth(.7 if heavy else .32)
    c.line(0,y,W,y)
rule(142,True)
for x,t in zip((3,128,254),('CHECK','FIRST PASS','CROSS-CHECK')):
    put(x,128,t,'Head',8,'#183F61')
rule(122,True)
rows=[
    ('Positive exceptions','77 through 6,563','77 by bit-set enumeration'),
    ('Finite traversal','155,771 residuals','Same 155,771 positions and counts'),
    ('Prime-power test','33,303 comparisons','45,626 on an alternative partition'),
    ('Four prime bounds','4 strict inequalities','4 strict inequalities with new enclosures'),
    ('Modular lemmas','Lean 4.33.1','Window and score lemmas checked')]
for i,row in enumerate(rows):
    for x,t in zip((3,128,254),row):
        put(x,108-18*i,t)
    rule(102-18*i,i==4)
put(3,16,'POSITION LIST   /   SHA-256','Head',7.5,'#183F61')
put(3,3,digest,'Mono',9.3)
c.save()
