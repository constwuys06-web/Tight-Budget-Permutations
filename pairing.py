"""Pair four columns. Entries retain their row and column identities."""
from itertools import islice

class Row:
    def __init__(self, x, y, n):
        self.k = len(x)
        self.edges = []
        self.bits = [bytearray(n), bytearray(n)]
        self.fringe = [[], []]
        for values, bits, fringe in zip((x,y), self.bits, self.fringe):
            for v in values:
                if type(v) is not int or not 0 <= v < n or bits[v]:
                    raise ValueError("invalid column")
                bits[v] = 1
                if v >= self.k:
                    fringe.append(v)

    def hits(self, t):
        a,b = self.bits
        k = self.k
        for i in range(max(0,t+1-k),min(t+1,k)):
            if a[i] and b[t-i]:
                yield (i,t-i)
        for i in self.fringe[0]:
            if i <= t and b[t-i]:
                yield (i,t-i)
        for j in self.fringe[1]:
            if 0 <= t-j < k and a[t-j]:
                yield (t-j,j)

    def take(self, edge):
        self.edges.append(edge)
        for v, flags, outer in zip(edge,self.bits,self.fringe):
            flags[v] = 0
            if v >= self.k:
                outer.remove(v)
            if flags[self.k-1]:
                outer.append(self.k-1)
        self.k -= 1

def solve(columns):
    if len(columns)!=2 or any(len(x)!=len(y) for x,y in columns):
        raise ValueError("need two rows with matched lengths")
    n = sum(len(x) for x,y in columns)
    if sum(sum(x)+sum(y) for x,y in columns)!=n*(n-1)//2:
        raise ValueError("wrong budget")
    rows = [Row(x,y,n) for x,y in columns]
    while (n:=sum(r.k for r in rows)):
        s,l = sorted(rows,key=lambda r:r.k)
        t = n-1
        if l.k==s.k:
            choice = next(((r,e) for r in rows for e in r.hits(t)),None)
            if choice is None:
                return None
            choice[0].take(choice[1])
        elif n==1 or l.k-s.k>1:
            l.take(next(l.hits(t)))
        elif (e:=next(s.hits(t),None)) is not None:
            s.take(e)
        elif (e:=next(s.hits(t-1),None)) is not None:
            s.take(e)
            l.take(next(l.hits(t)))
        else:
            a,b = [list(islice(l.hits(z),3)) for z in (t,t-1)]
            i,j = next((i,j) for i in a for j in b if i[0]!=j[0] and i[1]!=j[1])
            l.take(i)
            l.take(j)
    return [r.edges for r in rows]

def original(a,b):
    """Output slots aligned with the input order, even for unsorted blocks."""
    rows = solve([(x,range(len(x))) for x in (a,b)])
    table = [None]*(len(a)+len(b))
    slots = []
    for values,edges in zip((a,b),rows):
        for i,j in edges:
            table[i] = j
        slots.append([table[i] for i in values])
    return slots

def punctured(values):
    t = list(values)
    n = len(t)
    if (any(type(v) is not int or v<n-2 for v in t) or len(set(t))!=n
        or sum(t)!=3*n*(n-1)//2 or sum(v%2 for v in t)!=n//2):
        raise ValueError("invalid targets")
    blocks = [[v//2-(n+1-j)//2+1 for v in t if v%2==j] for j in range(2)]
    sigma = [None]*n
    for j,(x,slots) in enumerate(zip(blocks,original(*blocks))):
        for a,s in zip(x,slots):
            sigma[a+s] = 2*(len(x)-1-s)+j
    return sigma
