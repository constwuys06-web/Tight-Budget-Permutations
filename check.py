"""Definition-level tests. No constructor import."""
from functools import lru_cache

def verify(cols,rows):
    if rows is None or len(rows)!=2 or len(cols)!=2:
        return False
    out = []
    for (a,b),row in zip(cols,rows):
        for i,values in enumerate((a,b)):
            if any(len(e)!=2 or type(e[i]) is not int for e in row):
                return False
            if sorted(e[i] for e in row)!=sorted(values):
                return False
            if len(set(values))!=len(values) or any(type(x)!=int or x<0 for x in values):
                return False
        out.extend(x+y for x,y in row)
    return sorted(out)==list(range(len(out)))

def exact(cols):
    # Each legal edge covers its two column positions and one output.
    n = sum(len(x) for x,y in cols)
    incidence = [[] for _ in range(3*n)]
    off = n
    for x,y in cols:
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                if a+b<n:
                    cells = a+b,off+i,off+len(x)+j
                    mask = sum(1<<k for k in cells)
                    for k in cells:
                        incidence[k].append(mask)
        off += len(x)+len(y)
    def search(left):
        if left==0:
            return True
        bit = (left & ((1<<n)-1)).bit_length()-1
        return any(search(left^m) for m in incidence[bit] if left&m==m)
    return search((1<<(3*n))-1)

@lru_cache(None)
def inputs(k,w):
    # Partition w into k weakly increasing offsets.
    if k==0:
        return ((),) if w==0 else ()
    return tuple((a,)+tuple(i+a+1 for i in tail)
                 for a in range(w//k+1) for tail in inputs(k-1,w-a*k))

def instances(n,original=False):
    for p in range(n+1):
        q = n-p
        w = (n-(p-q)**2)//2
        if original:
            if p*q:
                for i in range(w+1):
                    for x in inputs(p,i):
                        for y in inputs(q,w-i):
                            yield ((x,tuple(range(p))),(y,tuple(range(q))))
            continue
        for i in range(w+1):
            for j in range(w-i+1):
                for k in range(w-i-j+1):
                    for x in inputs(p,i):
                        for y in inputs(p,j):
                            for z in inputs(q,k):
                                for t in inputs(q,w-i-j-k):
                                    yield ((x,y),(z,t))

