"""Independent checks of Francis's formula. All four cyclic cases are exhaustive."""
from itertools import product
from math import lcm, prod

def table(moduli):
    points = list(product(*(range(d) for d in moduli)))
    index = {x:i for i,x in enumerate(points)}
    assert len(points)==prod(moduli)
    def combine(x,y,sign):
        return index[tuple((a + sign*b) % m for a,b,m in zip(x,y,moduli))]
    add = [[combine(x,y,1) for y in points] for x in points]
    sub = [[combine(x,y,-1) for y in points] for x in points]
    return points, add, sub

def exhaustive(d):
    """Try each subset in increasing order, stopping when an equation first appears."""
    points, add, sub = table([d])
    maxima = [0,0]
    total = 0
    def extend(used, bits, start, ordinary):
        nonlocal total
        total += 1
        maxima[1] = max(maxima[1],len(used))
        if ordinary:
            maxima[0] = max(maxima[0],len(used))
        for x in range(start,d):
            bigger = bits | 1<<x
            # Either x is a summand, or it is the output of two *distinct* old summands.
            if any(bigger & (1<<add[x][y]) or
                   (sub[x][y]!=y and bits & (1<<sub[x][y])) for y in used):
                continue
            strong = (ordinary and not bigger & (1<<add[x][x]) and
                      all(add[y][y]!=x for y in used))
            extend(used+[x], bigger, x+1, strong)
    extend([],0,0,True)
    # All masks, using a second direct check of every pair inside a subset.
    naive=0
    direct=[0,0]
    for mask in range(1<<d):
        el=[i for i in range(d) if (mask>>i)&1]
        if any((mask>>((i+j)%d))&1 for i in el for j in el if i!=j):
            continue
        naive+=1
        direct[1]=max(direct[1],len(el))
        if all(not ((mask>>((i+i)%d))&1) for i in el):
            direct[0]=max(direct[0],len(el))
    assert naive==total and direct==maxima
    assert maxima==[d//3, d//3+1], (d,maxima)
    print(f"C{d}: exhaustive maxima {maxima}, checked all {total} admissible weak subsets.")

def construction(moduli):
    """All fibres in the indicated interval, plus one point in the preceding fibre."""
    m=lcm(*moduli)
    assert m==moduli[-1] and m%3==1
    k=m//3
    pts=list(product(*(range(d) for d in moduli)))
    ordinary={p for p in pts if k < p[-1] <= 2*k}
    witness=(0,)*(len(moduli)-1)+(k,)
    weak=ordinary | {witness}
    def add(a,b):
        return tuple((x+y)%d for x,y,d in zip(a,b,moduli))
    assert len(ordinary)==len(pts)//m*k
    assert len(weak)==len(ordinary)+1
    hits=[(x,y) for x in weak for y in weak if add(x,y) in weak]
    assert hits==[(witness,witness)]
    assert all(sum(p[:-1]==prefix for p in ordinary)==k for prefix in
               product(*(range(d) for d in moduli[:-1])))
    print(" x ".join("C"+str(d) for d in moduli),
          f"order {len(pts)}, exponent {m}, constructions {len(ordinary)}, {len(weak)}. Only the repeated summand returns.")

if __name__=="__main__":
    for m in [1,7,13,19]:
        exhaustive(m)
    for shape in [(7,7),(7,49),(7,7,7),(13,13),(7,91),(19,19)]:
        construction(shape)
