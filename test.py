"""Small functional tests and one-command reproduction. No child processes."""
from itertools import combinations, product
import check
import verify


def need(ok, label):
    if not ok:
        raise ValueError(label)


def values(p,r,m,h):
    """Signed minimum, ordinary minimum, equality. Assumes prime p, r,h >= 1, 1 <= m <= p**r."""
    if m==1 or h==1:
        return m,m,True
    P=1
    while P*p < m:
        P*=p
    c,w = divmod(m-1,P)
    signed = P * min(p,h*c+1) - int(h==2 and 2*c==p-1 and 2*m<p*P)
    ordinary = min((h*((m-1)//(p**i))+1)*p**i for i in range(r+1))
    same = (P==1 or h*c>=p or
            (h*w>=P-1 if (p-1)%h==0 else w>=P//p*((p-2)//h+1)))
    return signed,ordinary,same


def groups():
    # Enumerate signed coefficient budgets directly, without sign selection.
    for p,r,hmax in [(2,2,3),(3,2,3),(5,1,4)]:
        pts=list(product(range(p),repeat=r))
        for m in range(1,len(pts)+1):
            ans=[len(pts)]*(hmax+1)
            for subset in combinations(pts,m):
                states=[{(0,)*r}]+[set() for _ in range(hmax)]
                for a in subset:
                    new=[set() for _ in states]
                    for used,sums in enumerate(states):
                        for z in range(used-hmax,hmax-used+1):
                            new[used+abs(z)].update(
                                tuple((u+z*b)%p for u,b in zip(x,a)) for x in sums)
                    states=new
                for h in range(1,hmax+1):
                    ans[h]=min(ans[h],len(states[h]))
            for h in range(1,hmax+1):
                need(ans[h]==values(p,r,m,h)[0],(p,r,m,h,ans[h]))
    print("Direct signed coefficient enumeration passed in orders 4, 9 and 5.")


def orientation():
    # Every possible input of Lemma 2 in the plane over F_5.
    p=5
    pts=list(product(range(p),repeat=2))
    neg=lambda x: tuple(-i%p for i in x)
    rays=[v for v in pts if v<neg(v)]
    total=0
    for choice in combinations(rays,6):
        for B in product(*[(v,neg(v)) for v in choice]):
            if len({((x+u)%p,(y+v)%p) for x,y in B for u,v in B})>=15:
                break
        else:
            raise ValueError(("selection",choice))
        total+=1
    need(total==924,total)
    print("Sign selection passed on all 924 inputs in the plane over F_5.")


def comparison():
    need(values(5,2,2,3)==(4,4,True),"first threshold example")
    need(values(5,3,35,3)==(100,95,False),"second threshold example")
    for m,r,K,j in [(2,2,1,0),(35,3,25,1)]:
        p,h=5,3
        limit=h*(m-1)+1-int((p-1)%h!=0)
        need(K<=limit<K*p and (h*j+1)*K<=limit<(h*(j+1)+1)*K,
             ("cutoffs",m,K,j))
        need((m<=(j+1)*K)!=values(p,r,m,h)[2],("threshold",m))
    for p in (2,3,5,7,11,13):
        r=3
        for m in range(2,p**r+1):
            for h in range(2,p+2):
                s,u,same=values(p,r,m,h)
                need(s>=u and (s==u)==same,(p,r,m,h))
                if m>p and h<p:
                    f=h*(m-1)+1
                    delta=int((p-1)%h!=0)
                    K=1
                    while K*p+delta<=f:
                        K*=p
                    j=((f-delta)//K-1)//h
                    need(m<=(j+1)*K or s>u,("strict",p,m,h))
    print("Threshold examples (4, 4) and (100, 95) and comparison grid passed.")


if __name__=="__main__":
    check.check()
    verify.verify_certificate()
    verify.verify_estimates()
    groups()
    orientation()
    comparison()
