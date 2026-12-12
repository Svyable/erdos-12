from itertools import combinations
from math import lcm

def good(F):
    return all((b+c)%a for a,b,c in combinations(sorted(F),3))

def safe(F,r):
    return all((2*r)%a and all((r+b)%a for b in F if b>a) for a in F)

def step(F,L,r):
    assert L>0 and all(L%a==0 for a in F) and 0<=r<L and good(F) and safe(F,r)
    x=r+3*L
    G=F+(x,)
    M=lcm(L,x)
    s=(x+L)%M
    assert x>max(F,default=0) and x>2*L and good(G) and safe(G,s)
    return G,M,s

def main():
    counts=[0,0,0,0]
    for k in range(11):
        for F in combinations(range(1,11),k):
            if not good(F): continue
            counts[0]+=1
            L=lcm(*F)
            R=[r for r in range(L) if safe(F,r)]
            if not R: counts[1]+=1
            else: counts[2]+=1
            for r in R:
                step(F,L,r)
                counts[3]+=1
    assert good((3,6)) and safe((3,6),1) and not safe((3,6),0)
    assert good((2,3)) and not any(safe((2,),r) for r in range(2))
    assert good((2,)) and good((2,3,4))
    assert (2*1)%2==0  # x=2L is not a valid universal boundary
    G,L,r=(),1,0
    for _ in range(7): G,L,r=step(G,L,r)
    print('good, dead, extendible, certified-by-arithmetic one-step checks:',counts)
    print('7-step witness:',G)
if __name__=='__main__':main()
