"""Generate the analytic distance curves in Section 7, using ReportLab 4."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

c = Canvas(str(Path(__file__).with_name('branches.pdf')), pagesize=(474,168), invariant=1)
c.setAuthor('Postselection study')
c.setTitle('A fifth path of weight x: binary and three-block discrepancies')
ink, green, rust, grey = '#18354B', '#066D70', '#9F4727', '#536876'
def txt(x,y,label,col=ink,font='Helvetica',size=9,align='left'):
    c.setFillColor(HexColor(col))
    c.setFont(font,size)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,y,label)
def rule(x,y,X,Y,color,width=0.6,dash=()):
    c.setDash(list(dash))
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x,y,X,Y)
def A(t):
    return t*(1-t)/(2*(2-t))
def B(t):
    return t*(1-t)/(2*(1+t))
def C(t):
    return (1-t*t)/(2*(3-t))
X=lambda t:34+280*t
Y=lambda d:26+705*d
for d,t in [(0,'0'),(1/12,'1/12'),(1/6,'1/6')]:
    rule(X(0),Y(d),X(1),Y(d),'#CAD9DE')
    txt(28,Y(d)-3,t,grey,align='right')
for t,l in [(0,'0'),(.25,'1/4'),(.5,'1/2'),(.75,'3/4'),(1,'1')]:
    rule(X(t),Y(0),X(t),Y(0)-3,ink)
    txt(X(t),13,l,grey,align='center')
for t in [.5,.75]:
    rule(X(t),Y(0),X(t),Y(.18),'#A4B9BF',.7,[2,3])
rule(34,26,314,26,ink)
rule(34,26,34,156,ink)
txt(174,1,'Fifth-path weight',grey,align='center')
txt(37,156,'Total variation',ink,'Helvetica-Bold',9)
for f,color,style in [(A,rust,[3,2]),(B,green,[]),(C,ink,[])]:
    p=c.beginPath()
    p.moveTo(X(0),Y(f(0)))
    for j in range(1,401):
        p.lineTo(X(j/400),Y(f(j/400)))
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(1.7)
    c.setDash(style)
    c.drawPath(p)
    c.setFillColor(HexColor(color))
    c.circle(X(.75),Y(f(.75)),2.5,fill=1,stroke=0)
for y,f,col,label,d in [(134,C,ink,'12 | 3 | 45',[]),(111,B,green,'13 | 245',[]),(88,A,rust,'12 | 345',[3,2])]:
    rule(328,y,352,y,col,1.7,d)
    txt(359,y-3,label,col,'Helvetica-Bold',9)
txt(328,58,'At weight 3/4',ink,'Helvetica-Bold',9)
txt(328,43,'12 | 345       3/40',rust)
txt(328,30,'13 | 245       3/56',green)
c.showPage()
c.save()
