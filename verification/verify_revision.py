"""Exact checks specific to v2. Run with Python 3.9+ and assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, log
from verify_capacity import act, allocate, deficits, had, mat, mix


def fifth():
    """Obtain the fifteen binary distances directly from matrix block sums."""
    omega = set(range(5))
    failures = 0
    for k in range(1, 100):
        x = Q(k, 100)
        def gram(i, j):
            if 4 in (i, j):
                return x if i == j else Q(0)
            return (1-x) * (Q(1,4) if i//2 == j//2 else -Q(1,8))
        def tv(part):
            joint = [sum(gram(i,j) for i in B for j in B) for B in part]
            assert sum(joint) > 0
            return sum(abs(w/sum(joint) - sum(gram(i,i) for i in B))
                       for B,w in zip(part,joint))/2
        values = Counter(tv((A,omega-set(A))) for m in (1,2)
                         for A in combinations(sorted(omega),m))
        dpos = x*(1-x)/(2*(2-x))
        dneg = x*(1-x)/(2*(1+x))
        assert values == Counter([Q(0)]*9+[dpos]*2+[dneg]*4)
        assert max(values)==x*(1-x)/(2*min(1+x,2-x))
        failures += max(values)!=dneg
        assert tv(((0,1),(2,),(3,4)))==(1-x*x)/(2*(3-x))
        if k==75:
            assert dpos==Q(3,40) and dneg==Q(3,56)
    assert failures == 49
    print('Fifth path: 1485 splits, 99 three-block tests, old maximum fails at 49/99 grid points.')


def check_filter(rho,F):
    """Use the physical matrix for the trace and a separate demand network."""
    n=len(rho)
    I=range(n)
    joint=mat(n,lambda i,j:rho[i][j]*F[j][i])
    m=[rho[i][i] for i in I]
    return check_budget(m, joint)


def check_budget(m, joint):
    n=len(m)
    I=range(n)
    w=[joint[i][i] for i in I]
    r=[min(w[i],m[i]-w[i]) for i in I]
    network=mat(n,lambda i,j:r[i] if i==j else joint[i][j])
    e=allocate(network)
    assert (e is not None)==(max(g for S,g in deficits(network))<=0)
    if e is None:
        return 0
    mu,xi={},{}
    for i in I:
        if not m[i]:
            assert not any(e.get((i,j),0) for j in I)
            continue
        q=w[i]/m[i]
        h=min(q,1-q)
        slack=m[i]
        for j in I:
            share=e.get((i,j),0)
            if not share:
                continue
            assert h>0
            b=abs(share)/h
            slack-=b
            for y in [-1,1]:
                mu[i,j,y]=(b+y*share/h)/2
                xi[i,j,y]=q+y*h
        mu[i,None,0]=slack
        xi[i,None,0]=q
    assert sum(mu.values())==1 and min(mu.values())>=0
    assert all(0<=z<=1 for z in xi.values())
    total=0
    for mask in range(1,2**n):
        K=mat(n,lambda i,j:Q(((mask>>i)&1)*((mask>>j)&1)))
        for signs in product([-1,1],repeat=n-1):
            s=(1,)+signs
            U=mat(n,lambda i,j:Q(s[i]*s[j]))
            L=had(K,U)
            assert act(act(mu,K),U)==act(act(mu,U),K)==act(mu,L)
            for T in (L,mix(K,U,Q(2,5))):
                out=act(mu,T)
                mass=sum(m[i]*T[i][i] for i in I)
                pred=sum(joint[i][j]*T[i][j] for i in I for j in I)
                assert sum(out.values())==mass
                assert sum(v*xi[a] for a,v in out.items())==pred
                assert sum(v*(1-xi[a]) for a,v in out.items())==mass-pred
                total+=1
    return total


def filters():
    v=(12,3,4)
    F=mat(3,lambda i,j:Q(v[i]*v[j],169))
    accepted=checks=0
    for k in range(101):
        rho=mat(3,lambda i,j:Q(1,3) if i==j else Q(k,300))
        result=check_filter(rho,F)
        accepted+=bool(result)
        checks+=result
        if k==50:
            joint=had(rho,F)
            assert all(g<0 for s,g in deficits(joint)) and result==0
            assert sum(2*joint[i][j] for i,j in combinations(range(3),2))==Q(96,507)
            assert sum(min(joint[i][i],rho[i][i]-joint[i][i]) for i in range(3))==Q(50,507)
    # An unused path, a deterministic yes, a deterministic no, and an asymmetric row.
    state=mat(5,lambda i,j:Q(1,4) if i==j and i<4 else
              Q(-1,12) if {i,j}=={2,3} else Q(0))
    effect=mat(5,lambda i,j:Q(1) if i==j==0 else
               Q(1,3) if i==j==2 else Q(2,3) if i==j==3 else
               Q(1,4) if {i,j}=={2,3} else Q(0))
    count=check_filter(state,effect)
    assert count>0
    print('General effect: feasible %d/101. %d signed/mixture tests, %d boundary tests.'%
          (accepted,checks,count))


def complex_blocks():
    """Rank 2, 1, 3 paths in dimension 6. Gaussian rationals only.
    rho=(1-t)I/6 + t|a><a|/||a||^2, E=I/8 + 3|b><b|/(4||b||^2).
    """
    blocks=((0,1),(2,),(3,4,5))
    a=((1,0),(1,0),(1,1),(0,2),(1,0),(-1,0))
    b=((2,0),(0,1),(1,1),(0,-1),(1,0),(0,0))
    def rank(v,i,j):
        den=sum(x*x+y*y for x,y in v)
        x,y=v[i]
        u,z=v[j]
        return Q(x*u+y*z,den),Q(y*u-x*z,den)
    def entry(v,i,j,c,d):
        real,imag=rank(v,i,j)
        return c*real+d*(i==j),c*imag
    def product_entry(i,j):
        x,y=entry(a,i,j,t,(1-t)/6)
        u,z=entry(b,j,i,Q(3,4),Q(1,8))
        return x*u-y*z
    total=0
    for k in range(21):
        t=Q(k,20)
        m=[sum(entry(a,i,i,t,(1-t)/6)[0] for i in B) for B in blocks]
        joint=mat(3,lambda h,l:sum(product_entry(i,j) for i in blocks[h] for j in blocks[l]))
        assert sum(m)==1
        assert all(0<=joint[i][i]<=m[i] for i in range(3))
        if t:
            assert any(joint[i][j] for i,j in combinations(range(3),2))
            assert any(entry(a,i,j,t,(1-t)/6)[1]*entry(b,j,i,Q(3,4),Q(1,8))[1]
                       for i,j in combinations(range(6),2))
        total+=check_budget(m,joint)
    assert total
    print('Complex blocks of ranks (2,1,3): 21 density matrices, %d instrument checks.'%total)


def order():
    def response(h):
        g=min(h,15^h)
        return Q(1,4) if g in (0,1,2,4,7) else Q(3,4) if g==3 else Q(0)
    def born(B,h):
        z=[(1 if h&(1<<i)==0 else -1) if B&(1<<i) else 0 for i in range(4)]
        a,b=z[0]+z[1],z[2]+z[3]
        return Q(a*a+b*b-a*b,16)
    for h in range(16):
        assert born(15,h)==response(h)
        for B in range(1,16):
            pred=Q(bin(B).count("1"),8)*(response(h)+response(h^B))
            if not h:
                assert pred==born(B,0)
            if (B,h)==(1,3):
                assert pred==Q(1,8) and born(B,h)==Q(1,16)
    # Check all fifteen probe expressions on the two states with matching rates.
    for p in [(25,25,25,25),(70,10,10,10)]:
        for omit in range(5):
            S=[i for i in range(4) if i!=omit]
            P=sum(Q(p[i],100) for i in S)
            for C,c in [((0,1),18),((0,2),-9),((0,3),-9)]:
                g=sum((18 if i//2==j//2 else -9)*(1 if (i in C)==(j in C) else -1)
                      for i,j in combinations(S,2))
                assert g==c*(4 if len(S)==4 else 2)
                assert ((P+Q(g,100))/4<=P/2) == (omit!=0 or p[0]!=70 or c!=18)
    print('Sign group: 16 patterns, 15 branches, 30 signed probes. Both orders 1/8 vs 1/16.')


def delay():
    """Check rotations on the rational circle and exact Vandermonde witnesses."""
    def phase(t):
        return ((1-t*t)/(1+t*t),2*t/(1+t*t))
    def mul(a,b):
        return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    def sub(a,b):
        return (a[0]-b[0],a[1]-b[1])
    def mod2(a):
        return a[0]**2+a[1]**2
    def div(a,b):
        r,s=mul(a,(b[0],-b[1]))
        return (r/mod2(b),s/mod2(b))
    for j in range(1,101):
        x,y=phase(Q(1,j))
        u=mul((x,y),(x,y))
        f0=y*y
        v=mul(u,(x,-y))
        f1=v[1]**2
        f2=mul(u,v)[1]**2
        assert f0==f1 and f2==f0*(3-4*f0)**2
        assert f2<=3*f0+6*f1<=9*max(f0,f1)
        assert 0<=9-f2/f0<=24*f0
    for d in range(2,9):
        ratios=[]
        for n in (10,100,1000,10000):
            roots=[phase(Q(j,n)) for j in range(d)]
            assert all(mod2(t)==1 for t in roots)
            # Lagrange weights at -1, scaled by (-1)^(d-1).
            weights=[]
            for z in roots:
                a=(Q((-1)**(d-1)),Q(0))
                for w in roots:
                    if w!=z:
                        a=mul(a,div(sub((-1,0),w),sub(z,w)))
                weights.append(a)
            for k in range(d+1):
                m=(sum(z[0] for z in weights),sum(z[1] for z in weights))
                if k<d:
                    assert m==((-1)**(d-1-k),0)
                else:
                    ratios.append(mod2(m))
                weights=[mul(a,z) for a,z in zip(weights,roots)]
        bound=(2**d-1)**2
        assert ratios==sorted(ratios) and Q(99999,100000)*bound<ratios[-1]<=bound
    v=(1,0,0)
    rates=[]
    for _ in range(3):
        rates.append(v[2]**2)
        v=(v[2],v[0],v[1])
    assert rates==[0,0,1] and rates[2]>3*rates[0]+6*rates[1]
    print("Delays: 100 rational rotations, 28 exact Vandermonde cases (d=2..8), cyclic shift (0,0,1).")


def probes_and_controls():
    # Projection-only counterexample. Paths and sign gates use four-bit masks.
    def y(h):
        g=min(h,15^h)
        return Q(1,4) if g in (0,1,2,4,7) else Q(3,4) if g==3 else Q(0)
    def selective(i,B,h,f):
        return (f(h)+f(h^B))/2 if B&(1<<i) else Q(0)
    for A,B in [(1,3),(3,1)]:
        law=sum(selective(i,A,0,lambda h:selective(i,B,h,y)) for i in range(4))/4
        assert law==Q(3,32) and (A&B)==1 and law!=Q(1,16)
    def D(part):
        return sum(selective(0,B,0,y) for B in part)
    assert D((1,14))+D((2,13))+D((3,12))==1
    assert 2*D((1,2,12))+y(0)==Q(3,4)
    # Signed cycle coefficients in units of sqrt(2)/4.
    cyc={(0,1):1,(1,2):1,(2,3):1,(0,3):-1}
    assert sum(abs(x) for x in cyc.values())**2*2>16
    for signs in product([-1,1],repeat=4):
        for k in range(1,5):
            for S in combinations(range(4),k):
                signed=sum(signs[i]*signs[j]*cyc.get((i,j),0)
                           for i,j in combinations(S,2))
                assert 2*signed**2<=k**2
    # Four-path rotation control. K_1 then K_2 vs the reverse.
    for j in range(101):
        t=Q(j,100)
        c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
        assert c*c+s*s==1
        for i in (0,1):
            a,b=(1,0) if i==0 else (0,0)
            x,z=c*a-s*b,s*a+c*b
            x,z=(0,z) if i==0 else (x,0)
            assert (x+z)**2/4==(s*s/4 if i==0 else 0)
    print('Projections: 3/32 vs 1/16 both ways, three-block 1 vs 3/4. Signed cycle: 240 probes. Rotation: 101 pairs.')


def contrasts():
    pairs=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
    def squared(scores):
        return (max([0]+scores)-min([0]+scores))**2
    results={3:[],4:[]}
    for k in (3,4):
        for S in combinations(range(4),k):
            edges=list(combinations(S,2))
            for signs in product((-1,1),repeat=len(edges)):
                g=dict(zip(edges,signs))
                fine=[-1-sum(s for e,s in g.items() if i in e) if i in S else 0 for i in range(4)]
                scores=[squared(fine)]+[squared([g.get(e,0) for e in pair]) for pair in pairs]
                results[k].append(sum(scores))
                if S==(1,2,3) and signs==(-1,-1,1):
                    assert scores==[4,1,1,1] and fine==[0,1,-1,-1]
    assert (len(results[3]),max(results[3]))==(32,12)
    assert (len(results[4]),max(results[4]))==(64,28)
    from math import sqrt
    x=.015
    n1=ceil(12**2*log(400)/(2*(x/2)**2))
    n2=ceil(7*(sqrt(log(1920))+sqrt(log(20)))**2/(2*x**2))
    n3=ceil(2*7*log(20)/x**2)
    n4=ceil(2*5*log(20)/x**2)
    assert (n1,n2,n3,n4)==(7669075,312259,186402,133144)
    assert (4*n1,4*n2,4*n3,5*n4)==(30676300,1249036,745608,665720)
    print('96 scores: max squared ranges (12,28), targeted 7. Totals for 5% size and 95% power at .015: 30676300,1249036,745608,665720.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    fifth()
    filters()
    complex_blocks()
    order()
    delay()
    probes_and_controls()
    contrasts()
    assert ceil(7*log(20)/(2*0.0075**2))==186402
    assert ceil(12**2*log(400)/(2*0.015**2))==1917269
    print('PASS')
