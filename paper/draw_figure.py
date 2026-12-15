"""Build the paper's vector figure from the closed forms. Requires ReportLab 4."""
from math import sqrt
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

c = Canvas(str(Path(__file__).with_name("feasible.pdf")), pagesize=(538,217), invariant=1)
c.setTitle("Uniform four-path coefficients and the conditional probability of a pair")
c.setAuthor("Postselection study")
navy,teal,orange,gray = "#193448","#066E73","#A04621","#425969"
def color(col):
    return HexColor(col)
def line(x,y,X,Y,col=navy,width=.8,dash=()):
    c.setStrokeColor(color(col));c.setLineWidth(width);c.setDash(list(dash))
    c.line(x,y,X,Y);c.setDash([])
def text(x,y,s,font="Helvetica",size=10,col=navy,align="center"):
    c.setFillColor(color(col));c.setFont(font,size)
    {"left":c.drawString,"center":c.drawCentredString,"right":c.drawRightString}[align](x,y,s)
def polygon(points,fill,stroke):
    path = c.beginPath();path.moveTo(*points[0])
    for p in points[1:]: path.lineTo(*p)
    path.close(); c.setFillColor(color(fill));c.setStrokeColor(color(stroke));c.setLineWidth(1.15)
    c.drawPath(path,stroke=1,fill=1)
def dot(x,y,fill=navy):
    c.setFillColor(color(fill));c.circle(x,y,2.7,fill=1,stroke=0)
text(3,205,"(a)  Uniform fine probabilities","Helvetica-Bold",11,navy,"left")
text(264,205,"(b)  The event {1, 2} after selection","Helvetica-Bold",11,navy,"left")
top=(115,178);lo=(115-154/sqrt(3),24);hi=(230-lo[0],24)
corners=(top,lo,hi)
polygon(corners,"#FAE2D1",orange)
boundary=[]
for a,b in zip(corners,corners[1:]+corners[:1]):
    for k in [1,2]:
        boundary.append(tuple((a[i]*(3-k)+b[i]*k)/3 for i in [0,1]))
polygon(boundary,"#DCF1EF",teal)
cy=(178+24+24)/3
line(115,cy,115,178,navy,1.2)
for y in [cy,(cy+178)/2,178]: dot(115,y)
text(115,185,"u = 1/2","Times-Italic",11)
text(27,9,"v = 1/2","Times-Italic",11)
text(204,9,"w = 1/2","Times-Italic",11)
text(123,cy+1,"t = 0","Times-Italic",11,navy,"left")
text(109,(cy+178)/2-19,"t = 1/2","Times-Italic",9.5,navy,"right")
text(115,49,"Feasible","Helvetica-Bold",10,teal)
line(237,14,237,193,"#CED9DC",.55)
x=lambda t: 300+211*t
y=lambda p: 38+750*(p-.5)
c.setFillColor(color("#F0F8F7"));c.rect(300,30,105.5,151,fill=1,stroke=0)
for p,label in [(.5,"1/2"),(.6,"3/5"),(2/3,"2/3")]:
    line(300,y(p),511,y(p),"#CAD7DE",.6)
    text(292,y(p)-3,label,"Times-Roman",11,navy,"right")
line(300,30,511,30);line(300,30,300,181)
for t,label in [(0,"0"),(.5,"1/2"),(1,"1")]:
    line(x(t),27,x(t),30)
    text(x(t),14,label,"Times-Roman",11)
line(x(.5),30,x(.5),181,gray,.8,(3,3))
text(521,14,"t","Times-Italic",12)
text(353,169,"Feasible","Helvetica",10,teal)
text(459,169,"Excluded","Helvetica",10,orange)
line(300,38,511,38,navy,1.6)
text(506,46,"Binary or pooled","Helvetica",10,navy,"right")
for i in range(100):
    t=i/100; u=(i+1)/100
    line(x(t),y((1+t)/(2+t)),x(u),y((1+u)/(2+u)),teal if i<50 else orange,1.7)
for t in [0,.5,1]: dot(x(t),y((1+t)/(2+t)),navy)
text(478,98,"Three outcomes","Helvetica",10,orange)
c.showPage();c.save()
