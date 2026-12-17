"""Integer test of centered clocks on each parity and every internal turn."""
from functools import lru_cache
from itertools import product
from math import comb

@lru_cache(None)
def g(a,b):
    if not a or not b: return 0
    if a==1: return b%2
    return g(a-1,b)+2*g(b,a-1)+2*((a-1+b)%2)

def head(x,y,d):
    u,b=((y,abs(x)) if d%2==0 else (x,abs(y)))
    if d>=2: u=-u
    return 2*(g(u,b) if u>0 else -g(1-u,b))+(x+y)%2

def charge(x,y,vertical):
    if not x*y: return 0
    a,b=abs(x),abs(y)
    return 2*(-1 if vertical else 1)*(1 if x*y>0 else -1)*(g(a,b)+g(b,a)+(a+b)%2)

def S(k):
    return sum(4**r*comb(k,r)**2 for r in range(k+1))

def exact(n):
    k=(n-1)//2
    if n%2: return 2*(S(k)-1), S(k+1)-1-4*(k+1)**2
    return S(k+1)-S(k)-2, (S(k+2)-S(k+1))//2-1-(2*k+3)**2

def check(n,v):
    centers=list(product(sorted({(n-1)//2,n//2}),repeat=2))
    scale=len(centers)
    J={}
    B={}
    for x,y in product(range(n),repeat=2):
        vertical=((x+y)%2==v)
        B[x,y]=sum(charge(x-a,y-b,vertical) for a,b in centers)
        for d in ((0,2) if vertical else (1,3)):
            J[x,y,d]=sum(head(x-a,y-b,d) for a,b in centers)
    h,f=exact(n)
    assert max(J.values())-min(J.values())==scale*h
    assert sum(map(abs,B.values()))==scale*f
    rows=0
    for (x,y,d),j in J.items():
        for right in (True,False):
            e=(d+(1 if right else -1))%4
            a,b=((0,1),(1,0),(0,-1),(-1,0))[e]
            dest=x+a,y+b,e
            if dest in J:
                assert J[dest]-j+(1 if right else -1)*B[x,y]>=scale
                rows+=1
    return rows

if __name__=='__main__':
    print(sum(check(n,v) for n in range(1,65) for v in (0,1)),
          'legal turns passed, component ranges of the centered witnesses match the formulas for sides 1..64, both classes.')
