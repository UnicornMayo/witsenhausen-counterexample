"""Draw the central branches and the action label in the proposed introduction.

Run from the article root with Python, NumPy and ReportLab. The picture
illustrates the exact construction. None of its samples enter the proof.
"""
import json
from pathlib import Path
import numpy as np
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import reportlab
from reportlab.pdfbase.pdfmetrics import stringWidth, registerFont
from reportlab.pdfbase.ttfonts import TTFont
for name in ('Vera','VeraBd'):
    registerFont(TTFont(name,str(Path(reportlab.__file__).parent/'fonts'/(name+'.ttf'))))

data = json.loads(Path("checks/proof/I67/data/base.json").read_text())
cuts = np.array(data["cuts"], float)
cs = [np.array(data["pieces"][i]["coefficients"], float) for i in range(7,12)]
middle = [arr[0] for arr in cs]
pdf = Canvas("sections/central-label.pdf", pagesize=(445,155), invariant=1)
pdf.setTitle("Four source cuts and a label of the action")
ink, teal, orange = "#132F43","#005F60","#9B4A00"
axis, pale, muted = "#6B878E","#E2F2F0","#405F67"
def line(x,y,s,t,c,w=0.5):
    pdf.setStrokeColor(HexColor(c))
    pdf.setLineWidth(w)
    pdf.line(x,y,s,t)
def label(x,y,v,c=ink,size=9,font="Vera",where='c'):
    v=v.replace("-","−")
    pdf.setFont(font,size)
    pdf.setFillColor(HexColor(c))
    d = stringWidth(v,font,size)
    pdf.drawString(x-(d/2 if where=='c' else d if where=='r' else 0),y,v)
def marker(x,y,full=True):
    pdf.setStrokeColor(HexColor(ink))
    pdf.setFillColor(HexColor(ink if full else "#FFFFFF"))
    pdf.setLineWidth(.75)
    pdf.circle(x,y,1.45,stroke=1,fill=1)
def X(v):return 32+240*(v+17)/34
def Y(v):return 24+110*(v+15)/30
def L(v):return 310+124*(v+2.25)/4.5
for x,w in [(32,240),(310,124)]:
    for v in middle:
        pdf.setFillColor(HexColor(pale))
        pdf.rect(x,Y(v-.76),w,Y(v+.76)-Y(v-.76),stroke=0,fill=1)
    line(x,24,x+w,24,axis)
    line(x,24,x,134,axis)
for k in range(-2,3):
    v=middle[k+2]
    line(29,Y(v),32,Y(v),axis)
    label(28,Y(v)-3,("%.2f"%v if k else "0"),muted,6.8,where='r')
    line(L(k),21.5,L(k),24,axis)
    label(L(k),12.5,str(k),muted,8.5)
    if k<2:
        z=middle[k+3]
        line(L(k),Y(v+.76),L(k+1),Y(z-.76),orange,1.3)
    a=-15 if k==-2 else v-.76
    b=15 if k==2 else v+.76
    line(L(k),Y(a),L(k),Y(b),teal,2.4)
    line(307,Y(v),310,Y(v),axis)
    label(305,Y(v)-3,("%.2f"%v if k else "0"),muted,6.8,where='r')
for u in [cuts[8],cuts[9],0,cuts[10],cuts[11]]:
    if u!=0:
        pdf.setDash(2,2)
        line(X(u),24,X(u),134,orange,.57)
        pdf.setDash()
    line(X(u),21.5,X(u),24,axis)
    label(X(u),12.5,"%.2f"%u if u else "0",muted,8.5)
for i,coef in enumerate(cs,7):
    t=np.linspace(-1,1,141)
    xx=(cuts[i+1]+cuts[i])/2+t*(cuts[i+1]-cuts[i])/2
    vv=np.polynomial.legendre.legval(t,coef)
    path=pdf.beginPath()
    path.moveTo(X(xx[0]),Y(vv[0]))
    for x,y in zip(xx[1:],vv[1:]):path.lineTo(X(x),Y(y))
    pdf.setStrokeColor(HexColor(ink))
    pdf.setLineWidth(1.6)
    pdf.drawPath(path)
    if i>7: marker(X(xx[0]),Y(vv[0]))
    if i<11: marker(X(xx[-1]),Y(vv[-1]),False)
label(32,143,"Action  A(x)",ink,10,"VeraBd","l")
label(310,143,"Action  v",ink,10,"VeraBd","l")
label(145,2.1,"Source state  x",ink,9.6)
label(372,2.1,"Label",ink,9.6)
pdf.showPage()
pdf.save()
