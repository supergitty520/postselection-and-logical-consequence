"""Vector comparison for the examples in Section 8. Requires ReportLab 4."""
from math import atan2, cos, sin, sqrt, pi
from fractions import Fraction as Q
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth

c=Canvas(str(Path(__file__).with_name('support.pdf')),pagesize=(540,188),invariant=1)
c.setTitle('Record probabilities and the geometry of an excluded outcome')
c.setAuthor('Postselection study')
ink,gray,teal,rust,pale = '#193448','#435D6F','#086D72','#AF4825','#D4DEE3'
def label(x,y,t,color=ink,size=10,font='Helvetica',center=False):
    width=stringWidth(t,font,size)
    if center:x-=width/2
    assert 0<=x<=540-width
    c.setFont(font,size)
    c.setFillColor(HexColor(color))
    c.drawString(x,y,t)
def line(x1,y1,x2,y2,color=gray,width=0.7,dash=()):
    c.setLineWidth(width)
    c.setDash(list(dash))
    c.setStrokeColor(HexColor(color))
    c.line(x1,y1,x2,y2)
    c.setDash([])
def box(x,y,w,h,color):
    c.setFillColor(HexColor(color))
    c.rect(x,y,w,h,stroke=0,fill=1)
def arrow(x,y,x1,y1,color):
    a=atan2(y1-y,x1-x)
    line(x,y,x1,y1,color,2.25)
    for sign in (-1,1):
        line(x1,y1,x1-7*cos(a+sign*pi/7),y1-7*sin(a+sign*pi/7),color,2.25)
bold='Helvetica-Bold'
line(271,7,271,181,pale)
label(4,172,'(a)  Same labels, different probabilities',ink,11,bold)
label(288,172,'(b)  Same rank, different subspaces',ink,11,bold)
box(7,148,10,8,teal)
label(22,149,'Pooled fine records',teal,9.5)
box(133,148,10,8,rust)
label(148,149,'Direct measurement',rust,9.5)
base=30
for i,mark in enumerate(['0','1/3','2/3']):
    h=base+45*i
    line(24,h,254,h,gray if not i else pale,0.6,() if not i else (2,2))
    label(3,h-3,mark,gray,9)
for j,(a,b,t) in enumerate([(Q(1,2),Q(2,3),'12'),(Q(1,4),Q(1,6),'3'),(Q(1,4),Q(1,6),'4')]):
    x=64+76*j
    for shift,q,color in ((-12,a,teal),(12,b,rust)):
        y=float(q*135)
        box(x+shift-10,base,20,y,color)
        label(x+shift,base+y+4,str(q),color,9,bold,True)
    label(x,14,t,ink,10,bold,True)
x,y,d=337,40,103
line(x-38,y,526,y,teal,1)
line(x,22,x,152,gray,1)
label(295,145,'Axis 1',gray,9)
label(445,28,'Axis 0 = ker E',teal,9.5,bold)
line(x+d/sqrt(2),y+d/sqrt(2),x+d/sqrt(2),y,gray,0.6,(3,2))
arrow(x,y,x+d,y,teal)
arrow(x,y,x+d/sqrt(2),y+d/sqrt(2),rust)
c.setStrokeColor(HexColor(gray))
c.setLineWidth(0.8)
c.arc(x-26,y-26,x+26,y+26,0,45)
label(x+30,y+11,'45 degrees',gray,8.5)
label(414,121,'Rotated state',rust,10,bold)
label(414,107,'Success probability 1/2',rust,9.2)
label(445,55,'Initial state',teal,10,bold)
label(445,43,'Success impossible',teal,9.2)
c.save()
