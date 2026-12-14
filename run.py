"""python -I -B run.py [--full] [--lean]"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from pairing import solve, original, punctured
from check import instances, exact, verify

def require(ok):
    if not ok:
        raise ArithmeticError("independent check failed")

def test(full):
    total = bad = count = pin = failed = holes = 0
    for n in range(21 if full else 10):
        for cols in instances(n):
            total += 1
            p,q = [len(x) for x,y in cols]
            expected = not n or p!=q or any(n-1-a in y for x,y in cols for a in x)
            w = solve(cols)
            require(expected==exact(cols)==(w is not None))
            if expected:
                require(verify(cols,w))
            else:
                bad += 1
    print("ordered four-column / infeasible",total,bad,flush=True)
    for n in range(2,25 if full else 11):
        for cols in instances(n,True):
            count += 1
            (a,_),(b,_) = cols
            u,v = original(a[::-1],b)
            require(verify(cols,[list(zip(a[::-1],u)),list(zip(b,v))]))
            if len(a)==(n+1)//2:
                targets = [2*(i+len(x)-1)+j for j,x in enumerate((a,b)) for i in x]
                sig = punctured(targets[::-1])
                require(sorted(sig)==list(range(n)))
                require(sorted(2*i+s for i,s in enumerate(sig))==sorted(targets))
                holes += 1
            if n>16:
                continue
            for row,other in (cols,cols[::-1]):
                x,y = row
                for i in x:
                    j = n-1-i
                    if j not in y:
                        continue
                    pin += 1
                    left = (tuple(t for t in x if t!=i),tuple(t for t in y if t!=j))
                    m = len(other[0])//2
                    exc = (m>0 and other[0]==tuple(range(2*m))
                           and x==tuple(range(2*m-1))+(3*m-1,3*m) and j==m and i==3*m)
                    ok = exact((other,left))
                    require(ok!=exc)
                    failed += not ok
    print("original / punctured / prescribed / blocked",count,holes,pin,failed)
    example = [([0,1],[0,1]),([0,2,3],[0,1,2])]
    w = [[(0,0),(1,1)],[(0,1),(2,2),(3,0)]]
    require(verify(example,w))
    print("sample",example,w)
    w[1][0]=(0,2)
    require(not verify(example,w))
    for t in ([],[0]):
        require(punctured(t)==t)
    try:
        solve([([0,0],[0,1]),([2],[0])])
    except ValueError:
        print("damaged witness and repeated entry rejected")
    else:
        raise ValueError()
    if full:
        k=5000
        a=tuple(range(k))
        b=tuple(range(k-1))+(2*k-1,)
        u,v=original(a,b)
        require(verify([(a,a),(b,a)],[list(zip(a,u)),list(zip(b,v))]))
        print("stress n=10000 passed")

if __name__=="__main__":
    test("--full" in sys.argv)
    if "--lean" in sys.argv:
        import formal
        formal.check()
