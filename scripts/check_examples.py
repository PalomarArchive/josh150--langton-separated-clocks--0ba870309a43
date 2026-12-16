"""Enumerate the two small nonlinear examples and their internal moves."""
from itertools import product

def test(word, h, cost, phase, expected):
    # Counterclockwise circuit. From the opposite arrival only R stays in.
    m=len(word)
    def field(p):
        return sum(h[i] for i in p)+int(p[0]==p[1]==phase)
    values=set()
    rows=0
    for p in product(range(m),repeat=4):
        values.add(field(p))
        for z,i in enumerate(p):
            delta=cost if word[i]=='R' else 0
            q=p[:z]+((i+1)%m,)+p[z+1:]
            assert delta+field(q)-field(p)>=1
            rows+=1
    a=phase-1
    def f(x,y):
        return field((x,y,0,0))
    assert f(a,a)+f(phase,phase)-f(phase,a)-f(a,phase)==1
    assert max(values)-min(values)==expected
    print(word,rows,'internal inequalities passed. Field range',expected,'head range',cost)

if __name__=='__main__':
    test('LRR',(0,1,0),3,2,4)
    test('LRLRR',(0,1,0,1,0),2,4,4)
