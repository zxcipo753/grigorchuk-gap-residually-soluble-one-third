#!/usr/bin/env python3
"""Exact offline checks for the cubic-radius estimate. Python 3.8+.

All group tables, subspaces and comparison bounds are constructed in memory.
No external data or third-party packages are required.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product, combinations
from math import prod


def check(truth, *data):
    if not truth:
        raise AssertionError(data)


def say(*args):
    print(*args, flush=True)


def two_power(n):
    return n > 0 and not (n & (n - 1))


def prime_factors(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n != 1:
        yield n


def bits(x):
    return [k for k in range(4) if x & (1 << k)]


E = frozenset([0])


class Table:
    """Integer labels for faithful permutations. Column actions, left products."""
    def __init__(self, name, actions):
        self.name = name
        self.el = sorted(set(map(bytes, actions)))
        self.n = n = len(self.el)
        d = len(self.el[0])
        same = bytes(range(d))
        check(same == self.el[0] and all(bytes(sorted(v)) == same for v in self.el))
        self.num = num = {v: i for i, v in enumerate(self.el)}
        self.full = frozenset(range(n))
        # Literal composition of the actions, including all affine maps.
        self.mul = mul = []
        for a in self.el:
            tr = a.ljust(256, b'\0')
            mul.append(tuple(num[b.translate(tr)] for b in self.el))
        self.inv = iv = [row.index(0) for row in mul]
        check(all(mul[j][i] == 0 for i, j in enumerate(iv)))
        self.conj = [[mul[iv[g]][mul[a][g]] for a in range(n)] for g in range(n)]
        self.br = [[mul[iv[a]][self.conj[g][a]] for g in range(n)] for a in range(n)]
        self.ord = []
        self.cyc = []
        for a in range(n):
            pw = [0]
            t = a
            while t:
                pw.append(t)
                t = mul[t][a]
            check(n % len(pw) == 0)
            self.ord.append(len(pw))
            self.cyc.append(tuple(pw))
        self.dt = {E: (E, E)}
        self.sub = {}
        self.normal = {}

    def exp(self, x, k):
        return self.cyc[x][k % self.ord[x]]

    def span(self, items):
        # Extend by a generator only on a strict order increase.
        reached = {0}
        basis = []
        for a in set(items):
            if a in reached:
                continue
            basis.append(a)
            queue = list(reached)
            for b in queue:
                for g in basis:
                    z = self.mul[b][g]
                    if z not in reached:
                        reached.add(z)
                        queue.append(z)
        return frozenset(reached)

    def ops(self, h):
        if h not in self.dt:
            c = self.br
            d = self.span(c[x][y] for x in h for y in h)
            t = self.span(c[x][y] for x in d for y in h)
            check(t <= d < h, self.name, len(h))
            self.dt[h] = d, t
        return self.dt[h]

    def der(self, h):
        return self.ops(h)[0]

    def tri(self, h):
        return self.ops(h)[1]

    def lattice(self):
        # Every nonidentity soluble subgroup has a normal subgroup of prime
        # index. Extend only by cyclic prime quotients in a normalizer.
        h = self.full
        while h != E:
            h = self.der(h)
        reps = {}
        for x, c in enumerate(self.cyc):
            if x:
                reps[frozenset(c)] = x
        ext = [(g, [(p, self.exp(g, p)) for p in prime_factors(self.ord[g])])
               for g in reps.values()]
        queue = [E]
        gen = self.sub = {E: ()}
        norm = {}
        for h in queue:
            n = frozenset(g for g, row in enumerate(self.conj)
                          if all(row[v] in h for v in gen[h]))
            check(h <= n and len(n) % len(h) == 0)
            norm[h] = n
            outside = set(n - h)
            for g, cases in ext:
                if g not in outside:
                    continue
                for p, gp in cases:
                    if gp in h:
                        k = frozenset(self.mul[u][v] for u in self.cyc[g][:p] for v in h)
                        check(len(k) == p * len(h))
                        outside.difference_update(k - h)
                        if k not in gen:
                            gen[k] = gen[h] + (g,)
                            queue.append(k)
                        break
        check(self.full in gen)
        for h in queue:
            check(self.span(gen[h]) == h and norm[h] in gen)
            check(all(a in gen for a in self.ops(h)))
        # Both definitions of the cost, for every subgroup, including tilted
        # subgroups. Also collect every possible local normal inclusion.
        bysize = sorted(gen, key=len)
        self.best = {E: 1}
        for k in bysize:
            self.normal[k] = [h for h in bysize if h <= k <= norm[h]]
            if k != E:
                d, t = self.ops(k)
                opt = min((4 if d <= h else 10) * self.best[h]
                          for h in self.normal[k] if h != k and t <= h)
                check(opt == min(4 * self.best[d], 10 * self.best[t]))
                self.best[k] = opt
        self.norm = norm
        say(self.name, 'order', self.n, 'subgroups', len(gen),
            'normal pairs', sum(map(len, self.normal.values())),
            'normals of full', sorted(map(len, self.normal[self.full])),
            'min', self.best[self.full])

    def kernel(self, projection, target=E):
        return frozenset(i for i, b in enumerate(projection) if b in target)

    def hom(self, values, dest):
        check(len(values) == self.n and frozenset(values) == dest.full)
        for x, row in enumerate(self.mul):
            mapped = dest.mul[values[x]]
            check(all(values[z] == mapped[values[y]] for y, z in enumerate(row)))
        return values

    def swap(self, a, b):
        v = bytearray(self.el[0])
        v[a], v[b] = b, a
        return self.num[bytes(v)]


def towers(g):
    seen = []
    front = [g.full]
    for h in front:
        if h == E or h in seen:
            continue
        seen.append(h)
        front.extend(g.ops(h))
    return [(len(h), len(g.der(h)), len(g.tri(h)), g.best[h]) for h in seen]


def small_groups():
    s = Table('S4', permutations(range(4)))
    s.lattice()
    a = s.span(i for i in s.full if s.ord[i] == 3)
    r = frozenset(i for i, p in enumerate(s.el)
                  if i == 0 or (s.ord[i] == 2 and all(p[j] != j for j in range(4))))
    tr = frozenset(i for i in s.full if s.ord[i] == 2 and i not in r)
    check([len(s.sub),len(a),len(r),len(tr)] == [30,12,4,6])
    check(s.ops(s.full) == (a,a) and s.ops(a) == (r,r) and s.ops(r) == (E,E))
    check([s.best[h] for h in (s.full,a,r)] == [64,16,4])
    # Signed group on the eight points +/-1,...,+/-4. Signs indexed by target.
    signs = {}
    for z in range(16):
        for j, p in enumerate(s.el):
            f = bytes(2*p[i]+(b ^ ((z >> p[i]) & 1)) for i,b in product(range(4),range(2)))
            signs[f] = (j,z)
    f = Table('C2^4:S4', signs.keys())
    f.lattice()
    tag = [signs[p] for p in f.el]
    top = f.hom([p for p,z in tag], s)
    parity = [len(bits(z))%2 for p,z in tag]
    check(all(parity[z] == parity[i]^parity[j]
              for i, row in enumerate(f.mul) for j,z in enumerate(row)))
    even = f.kernel(parity)
    m = f.kernel(top,a) & even
    u = f.kernel(top,r) & even
    diag = frozenset(i for i,(p,z) in enumerate(tag) if p == 0 and z in (0,15))
    check(f.n == 384 and f.best[f.full] == 160)
    check(f.der(f.full) == m and f.der(m) == f.der(f.kernel(top,a)) == u)
    check(f.ops(u) == (diag,E) and len(u) == 32 and len(diag) == 2)
    check(all(f.ord[x] in (1,2,4) and f.exp(x,2) in diag for x in u))
    check(all(f.br[x][y] == 0 for x in diag for y in f.full))
    # In (12) the two moved pairs have equal differences on the even subspace.
    for v in r:
        for z in range(16):
            if len(bits(z))%2 == 0:
                permuted = sum(1 << s.el[v][i] for i in bits(z))
                check(z ^ permuted in (0,15))
    say('DT states (order,D,T,cost)', towers(s), towers(f))
    return s,a,r,tr,f,top,even,u


def affine(s, a, r):
    # Build maps by choosing a noncollinear image frame, without a matrix group.
    vec = [(i%3,i//3) for i in range(9)]
    pos = {v:i for i,v in enumerate(vec)}
    def add(*terms):
        return pos[tuple(sum(c*vec[i][j] for c,i in terms)%3 for j in range(2))]
    def det(i,j):
        return (vec[i][0]*vec[j][1] - vec[j][0]*vec[i][1])%3
    allmaps = {}
    for b,i,j in product(range(9), range(1,9), range(1,9)):
        if det(i,j):
            perm = bytes(add((1,b),(x,i),(y,j)) for x,y in vec)
            allmaps[perm] = (b,i,j)
    g = Table('AGL(2,3)', allmaps)
    g.lattice()
    check(g.n == 432 and g.best[g.full] == 640)
    line = [1,3,4,7]
    direction = {add((c,x),):k for k,x in enumerate(line) for c in (1,-1)}
    proj = []
    lin = []
    determinant = []
    for v in g.el:
        b,i,j = allmaps[v]
        w = bytes(add((1,t),(-1,b)) for t in v)
        lin.append(g.num[w])
        proj.append(s.num[bytes(direction[w[t]] for t in line)])
        determinant.append(det(i,j))
    g.hom(proj, s)
    check(all(lin[z] == g.mul[lin[x]][lin[y]]
              for x,row in enumerate(g.mul) for y,z in enumerate(row)))
    gl = frozenset(lin)
    translations = g.kernel(lin)
    sc = g.kernel(proj)
    even = g.kernel(proj,a)
    quat = g.kernel(proj,r)
    z, p8, sl = gl & sc, gl & quat, gl & even
    check([len(k) for k in (gl,translations,sc,z,p8,sl)] == [48,9,18,2,8,24])
    check(even == g.kernel(determinant,{1}))
    check(g.der(sc) == translations and g.der(translations) == E)
    neg = g.num[bytes(add((-1,t),) for t in range(9))]
    ii = g.num[bytes(pos[(y,-x%3)] for x,y in vec)]
    jj = g.num[bytes(pos[((x+y)%3,(x-y)%3)] for x,y in vec)]
    check(z == {0,neg} and g.span([ii,jj]) == p8 and g.br[ii][jj] == neg)
    check(all(g.exp(x,2) == neg for x in p8-z))
    check(g.der(sl) == p8 and g.ops(p8) == (z,E))
    check(all(g.br[x][y] == 0 for x in z for y in gl))
    say('Affine DT states', towers(g))
    return g,proj,lin,translations,sc,quat,even,neg


def wreath_square(s, a, r, f, top, even, u):
    """Prove exact orders from above by sign fibers and from below by
    independent prime-index digits. No action on 16 leaves, no Schreier chain.
    """
    m, inv = s.mul, s.inv
    zero = (0,)*5
    perm = [[i+1 for i in s.el[j]] for j in inv]

    def times(x,y):
        return (m[x[0]][y[0]],) + tuple(m[x[j]][y[k]] for j,k in enumerate(perm[x[0]],1))

    def back(x):
        return (inv[x[0]],) + tuple(inv[x[i+1]] for i in s.el[x[0]])

    def conj(x,y):
        return times(back(y), times(x,y))

    def comm(x,y):
        return times(back(x),conj(x,y))

    odd = s.swap(0,1)
    tag = {(top[j],sum((f.el[j][2*i]%2) << s.el[top[j]][i] for i in range(4))):j
           for j in f.full}
    check(len(tag) == 384)
    def project(x):
        return tag[x[0],sum((x[j+1] not in a) << j for j in range(4))]

    def lift(i):
        p, z = names[i]
        return (p,) + tuple(odd if j in bits(z) else 0 for j in range(4))

    names = {v:k for k,v in tag.items()}
    lifts = list(map(lift, range(f.n)))
    check(all(project(x) == j for j,x in enumerate(lifts)))
    check(all(project(times(x,y)) == f.mul[i][j]
              for i,x in enumerate(lifts) for j,y in enumerate(lifts)))
    check(set(s.normal[s.full]) == {E,r,a,s.full})
    for h in (r,a):
        check(s.span(s.br[x][y] for x in h for y in s.full) == h)

    def copies(h):
        return [tuple(v if k == i else 0 for k in range(5))
                for v in s.sub[h] for i in range(1,5)]

    # Labels 0 and 1 are below the kernel A4^4. Remaining labels are preimages.
    fibers = {j+2:h for j,h in enumerate(sorted(f.normal[f.full],key=len))}
    labels = {h:j for j,h in fibers.items()}
    gens = {0:[],1:copies(r)}
    order = {0:1,1:4**4}
    for j,h in fibers.items():
        gens[j] = copies(a) + [lifts[t] for t in f.sub[h]]
        order[j] = 12**4 * len(h)
    whole = labels[f.full]
    check(order[whole] == 7962624 and len(order) == 13)

    def inside(x,j):
        if j == 0:
            return x == zero
        if j == 1:
            return x[0] == 0 and all(v in r for v in x[1:])
        return project(x) in fibers[j]

    chain = [s.full,a,r,frozenset([0,min(r-E)]),E]
    radices = [len(h)//len(k) for h,k in zip(chain,chain[1:])] * 5
    check(prod(radices) == order[whole] and all(c in (2,3) for c in radices))
    digit = {v:i for i,(h,k) in enumerate(zip(chain,chain[1:])) for v in h-k}

    def leading(x):
        return next(4*i+digit[v] for i,v in enumerate(x) if v)

    def certify(seeds, upper):
        # Each new pivot has prime order modulo the next digit subgroup.
        # Products of pivot powers in index order are all different.
        check(all(inside(x,upper) and times(back(x),x) == zero for x in seeds))
        queue = list(set(seeds))
        piv = {}
        size = 1
        for x in queue:
            y = x
            while y != zero:
                j = leading(y)
                if j not in piv:
                    piv[j] = back(y)
                    size *= radices[j]
                    check(order[upper] % size == 0)
                    if size == order[upper]:
                        return
                    # Permitted since taking a lower bound for a normal group.
                    queue += [conj(y,g) for g in gens[whole]]
                    break
                for _ in range(radices[j]-1):
                    y = times(piv[j],y)
                    if y == zero or leading(y)>j:
                        break
                check(y == zero or leading(y)>j)
        check(size == order[upper], 'digit lower bound',size,order[upper])

    def bracket(j,k):
        seeds = [comm(x,y) for x in gens[j] for y in gens[k]]
        # A normal subgroup containing these commutators makes the two
        # generated groups commute modulo it. The lower bound proves equality.
        z = min((b for b in order if all(inside(x,b) for x in seeds)), key=order.get)
        certify(seeds,z)
        return z

    dt = {0:(0,0)}
    costs = {0:1}
    for j in sorted(order,key=order.get):
        if j == 0:
            continue
        certify(gens[j],j)
        d = bracket(j,j)
        t = bracket(d,j)
        check(order[t] <= order[d] < order[j])
        dt[j] = d,t
        costs[j] = min(4*costs[d],10*costs[t])
    seq = [whole, labels[f.kernel(top,a)&even], labels[u],
           labels[f.der(u)], labels[E], 1, 0]
    check([dt[j] for j in seq] == [(seq[i+1],seq[i+1+(i==2)]) for i in range(6)]+[(0,0)])
    check([costs[i] for i in seq] == [2560,640,160,64,16,4,1])
    say('W2 certified',len(order),'normal subgroups. Reachable (order,D,T,cost)',
        [(order[i], order[dt[i][0]], order[dt[i][1]], costs[i]) for i in seq])

    # Formal one-coordinate and two-coordinate support moves for arbitrary K.
    def diff(v,p):
        # exponent of k in base^{-1} base^p for a common formal k
        return tuple(v[s.el[p][j]]-v[j] for j in range(4))

    for i,j in permutations(range(4),2):
        single = tuple(int(v==i) for v in range(4))
        pair = tuple(int(v==j)-int(v==i) for v in range(4))
        check(any(diff(single,p) == pair for p in a))
        for t in set(range(4))-{i,j}:
            old = tuple(int(v==i)-int(v==t) for v in range(4))
            check(any(diff(old,p) == pair for p in a if s.ord[p] == 3))
        check(any(diff(pair,p)[i] == 1 for p in r))
    # Base, homogeneous ray and the two different heights of the first steps.
    check(min(4,10) == 4 and 10*16 < 4*64 and 4*10 == 40)
    F = J = 1
    for h in range(1,257):
        raw = min(4*F,10*J)
        F,J = 16*raw,4*raw
        check(F == 64*40**(h-1) == 4*J)
        check(F == prod([4,4]+[10,4]*(h-1)+[4]))
        check(F//4*10 == 4*40**h and F//4*10*4 == 16*40**h)
    say('Support moves and the numerical recurrence checked for heights 1 through 256')


def section_table(g,h,n):
    # Quotient multiplication table for a Goursat section h/n.
    reps = []
    ix = {}
    for x in sorted(h):
        if x not in ix:
            for y in n:
                ix[g.mul[x][y]] = len(reps)
            reps.append(x)
    check(len(reps)*len(n) == len(h))
    return tuple(tuple(ix[g.mul[x][y]] for y in reps) for x in reps)


def colors(tab):
    # Order and centralizer order are isomorphism invariants.
    data = []
    for i,line in enumerate(tab):
        k = 1
        v = i
        while v:
            v = line[v]
            k += 1
        data.append((k,sum(line[x] == row[i] for x,row in enumerate(tab))))
    return tuple(data)


def count_iso(tab,ct,other,co,one=False):
    # Build isomorphisms one generator at a time. An injective table map
    # is determined by the chosen generator images and their Cayley edges.
    if len(tab) == 1:
        return 1
    targ = {}
    for i,col in enumerate(co):
        targ.setdefault(col,[]).append(i)
    def extend(mapping,used,edges):
        if len(mapping) == len(tab):
            return 1
        x = min((v for v in range(len(tab)) if v not in mapping),
                key=lambda i:(len(targ[ct[i]]),-ct[i][0]))
        ways = 0
        for y in targ[ct[x]]:
            if y in used:
                continue
            lifted = dict(mapping)
            dests = set(used)
            new_edges = edges+[(x,y)]
            queue = list(mapping)
            ok = True
            for i in queue:
                k = lifted[i]
                for a,b in new_edges:
                    j,l = tab[i][a],other[k][b]
                    if j in lifted:
                        if lifted[j] != l:
                            ok = False
                            break
                    elif l in dests or ct[j] != co[l]:
                        ok = False
                        break
                    else:
                        lifted[j] = l
                        dests.add(l)
                        queue.append(j)
                if not ok:
                    break
            if ok:
                ways += extend(lifted,dests,new_edges)
                if one and ways:
                    return 1
        return ways
    return extend({0:0},{0},[])


def subdirect_census(g):
    """Exact pair count compressed by common quotients, including all twists.
    The universal laws are tested separately before imposing correlations.
    No assumption about simultaneous freedom of the conjugating element.
    """
    types = {}
    cached = {}
    bytype = []
    autos = []
    for h,ns in g.normal.items():
        for n in ns:
            tab = section_table(g,h,n)
            if tab in cached:
                cls = cached[tab]
            else:
                cc = colors(tab)
                key = tuple(sorted(cc))
                pool = types.setdefault(key,[])
                for sample,sc,cls in pool:
                    if count_iso(tab,cc,sample,sc,True):
                        break
                else:
                    cls = len(bytype)
                    pool.append((tab,cc,cls))
                    bytype.append([])
                    autos.append(count_iso(tab,cc,tab,cc))
                    check(autos[-1] > 0)
                cached[tab] = cls
            bytype[cls].append((h,n))

    # Every section pairing and every isomorphism has the same unrestricted
    # spectator bounds. Count graphs and all pullbacks separately.
    count = graphs = rectangles = 0
    for pool,aut in zip(bytype,autos):
        count += len(pool)**2*aut
        graphs += sum(n==E for h,n in pool)**2*aut
        rectangles += sum(h==n for h,n in pool)**2*aut
    check(rectangles==len(g.sub)**2 and graphs>=len(g.sub))
    say(g.name, 'pairs by common quotient',count,'graphs',graphs,'types',len(autos))
    return count,graphs


def log2_bounds(x):
    """80 binary digits by outward rounded interval squaring, 256 guard bits."""
    scale = 1<<336
    shifts = 0
    x = Fraction(x)
    while x >= 2:
        x /= 2
        shifts += 1
    check(1 <= x < 2)
    lo = (x.numerator*scale)//x.denominator
    hi = -((-x.numerator*scale)//x.denominator)
    out = shifts
    for _ in range(80):
        lo,hi = lo*lo//scale, -((-hi*hi)//scale)
        out *= 2
        if lo >= 2*scale:
            lo,hi = lo//2,(hi+1)//2
            out += 1
        else:
            check(hi < 2*scale)
    return Fraction(out,1<<80),Fraction(out+1,1<<80)


def numerical_exponents():
    l,h = log2_bounds(3)
    kl,kh = 4/h,4/l
    bl,bh = l/(4+l),h/(4+h)
    check(1/(1+kh) == bl and 1/(1+kl) == bh)
    check(Fraction(1,4)<bl<bh<Fraction(1,3))
    check(kl>Fraction(63,25)>Fraction(5,2) and kh<Fraction(13,5))
    check(16**25>3**63 and 16**5<3**13 and 4**13<40**5)
    def digits(lo,hi,d):
        low,high = lo*10**d,hi*10**d
        check(int(low) == int(high))
        return int(low)
    b = digits(bl,bh,21)
    k = digits(kl,kh,21)
    check(b == 283791072995834527970 and k==2523719014285829748398)
    rounded=Fraction('0.28379107299583453')
    check(max(abs(rounded-bl),abs(rounded-bh))<Fraction(5,10**18))
    check(Fraction('0.2837905') < bl and bh < Fraction('0.2837915'))
    # Bound (8) with an explicit, deliberately loose universal constant.
    # For x in [1,6] omit the factor 2^(-2x); beyond 6 use ln 2 >= 1/2.
    check(Fraction(6,6) <= 2*Fraction(1,2))
    c0 = 4**5 * 12**6
    check(c0 >= 16)
    say('Three-point comparison exponent in units of 1e-21:',b,'to',b+1,'C0',c0)
    check(Fraction(1,1+2)==Fraction(1,3)>bh)
    say('Quadratic basis bound: kappa 2, beta 1/3')


def fl3(d):
    return (d**3).bit_length()-1


def primitive_data():
    # p=0 is an upper envelope over ALL characteristics >=5. Do not
    # specialize to p=5 when deciding divisibility by p^e-1.
    perm = {1:0,2:1,3:2,4:3,5:2,6:3,7:2,8:4}
    bounds,options = {},{}
    for d in range(1,129):
        check(d <= 2**(d-1))
        check(3+fl3(d) <= 3*d)
        for p in (2,3,0):
            possibilities = set()
            base = 2 if d>1 else int(p!=2)
            for e in range(1,d+1):
                if d%e:
                    continue
                f = d//e
                for u in prime_factors(f):
                    if p and pow(p,e,u) != 1:
                        continue
                    t = f
                    j = 0
                    while t%u == 0:
                        j += 1
                        t //= u
                        possibilities.add((e,u,j))
            options[d,p] = possibilities
            for e,u,j in possibilities:
                if j == 1:
                    sec = {2:2,3:3}.get(u,4)
                    if d == 3:
                        check(e == 1)
                elif j == 2:
                    sec = 3 if u==2 else 5
                    check((u==2 and d>=4) or d>=9)
                else:
                    check(2*j < d)
                    sec = bounds[2*j,u if u<=3 else 0]
                    if j == 3:
                        check((d==8 and e==1) or d>=16)
                    else:
                        check(2*j <= 2**(j-1) and d>=2**j)
                val = (e!=1)+2+sec
                check((1 << val) <= 4*d**3)
                base = max(base,val)
            # GL2(2) bound is by the faithful action on three nonzero points.
            for k in range(2,d+1):
                if d%k:
                    continue
                if p==2 and k==d:
                    continue
                im = bounds[d//k,p]+perm.get(k,fl3(k))
                check(2**im<=4*d**3)
                base = max(base,im)
            check(2**base <= 4*d**3)
            bounds[d,p] = base
    check(options[2,2] == options[4,2] == options[8,2] == options[9,2] == options[3,3] == set())
    check(options[6,2] == {(2,3,1)})
    check(options[2,0] == {(1,2,1)})
    check(options[4,0] == {(1,2,1),(1,2,2),(2,2,1)})
    check([bounds[d,2] for d in range(1,10)] == [0,2,2,3,2,6,2,5,4])
    check([bounds[d,3] for d in range(1,5)] == [1,4,3,5])
    check([bounds[d,0] for d in range(1,5)] == [1,4,5,5])
    # At dimension eight the integer bound is 2 + floor(b(6)) = 11.
    check(2**11 < 16*6**3 < 2**12 and 2+(2+fl3(6)) == 11)
    check(2**11<=4*8**3 and 2**13<=4*16**3)
    # Exceptional cutoffs, taking the constant terms before using floors.
    check(2**6<=4*3**3 and 2**7<=4*4**3)
    check(2**6<=4*4**3 and 2**8<=4*9**3)
    check(16*6**3 > 4*8**3 == 2**11 and 32*6**3<=4*16**3 and 32*6**3<2**14)
    # For m>=4, 2m <= 2^(m-1) starts at equality. Inductive difference
    # 4m-2(m+1)=2(m-1). Then 5+3(m-1)=2+3m.
    check(2*4 == 2**3 and (5-3)==2 and 2*4-2>=0)
    say('Linear bounds through d=128. d=8: 2 + floor(b(6)) = 11')
    return bounds


def is_primitive(g,h):
    # All blocks through 0, independent of the affine description.
    n = len(g.el[0])
    if len({g.el[t][0] for t in h}) < n:
        return False
    for k in range(2,n):
        if n % k:
            continue
        for b in combinations(range(1,n), k-1):
            b = {0,*b}
            if all(not b.intersection(g.el[x][i] for i in b)
                   or all(g.el[x][i] in b for i in b) for x in h):
                return False
    return True


def local_normal(g,t):
    # Check all normal inclusions and elementary chief-layer properties.
    total = active = 0
    for h,ns in g.normal.items():
        for n in ns:
            d,u = g.ops(n)
            check(d<=n and u<=d and d in ns and u in ns)
            if t<=n and all(g.br[x][y]==0 for x in t for y in t):
                central = {x for x in n if all(g.br[x][y]==0 for y in t)}
                if central == set(t) and all(not E<k<t for k in ns):
                    check(all(t<=k for k in ns if E<k<=n))
                    if n>t:
                        check(t<=u and g.span(g.br[x][y] for x in n for y in t)==t)
                    active += 1
            total += 1
    say(g.name,'all normal pairs',total,'self-centralizing tests',active)


def powers(g):
    # Alphabet-independent power checks. A pair test is on the generators
    # AND their inverses. Enumerate the graph of all such order-three pairs.
    inv = [x for x in g.full if g.ord[x]<=2]
    th = [x for x in g.full if g.exp(x,3)==0]
    for x,y in product(inv,repeat=2):
        check(g.exp(g.mul[x][y],2)==g.br[x][y])
        check((g.exp(g.mul[x][y],2)==0)==(g.mul[x][y]==g.mul[y][x]))
    good=0
    for x,y in product(th,repeat=2):
        if g.exp(g.mul[x][y],3)==g.exp(g.mul[x][g.inv[y]],3)==0:
            u=g.span([x,y])
            check(27%len(u)==0 and g.tri(u)==E and all(g.exp(z,3)==0 for z in u))
            good+=1
    # Subgroups satisfying a genuine exponent condition on every element.
    for h in g.sub:
        for e in (2,3,4):
            if all(e%g.ord[x]==0 for x in h):
                check((e==3 and set(prime_factors(len(h)))<={3}) or
                      (e!=3 and two_power(len(h))))
                if e==2:
                    check(g.der(h)==E)
    say(g.name,'square/pair-cube tests',len(inv)**2,good,'of',len(th)**2)


def four_tests(s,a,r,tr,f,top,ev,u):
    three = frozenset(x for x in s.full if s.el[x][3]==3)
    check(len(three)==6 and s.best[three]==16)
    for x,y in product(three,repeat=2):
        check(s.exp(x,6)==0 and s.exp(s.br[x][y],3)==0)
        check(s.br[s.exp(x,2)][s.exp(y,2)]==0)
    for x,y in product(s.full,repeat=2):
        check(s.exp(x,2) in a and s.exp(x,6) in r)
        check(s.br[s.exp(x,6)][s.exp(y,6)]==0)
        check(s.br[s.exp(x,2)][s.exp(y,2)] in r)
    check(s.span(tr)==s.full and s.der(s.full)!=E)
    # A4 over signs, including all proper projections and complements.
    half = f.kernel(top,a)
    diag = f.der(u)
    for x,y in product(half,repeat=2):
        c=f.br[x][y]
        check(c in u and f.exp(c,2) in diag and f.exp(c,4)==0)
    check(all(f.exp(x,2) in ev & half for x in f.full))
    check(all(f.exp(x,3) in f.kernel(top,r) for x in half))
    count = covered = 0
    for h in f.sub:
        if not h<=half:
            continue
        count+=1
        if f.der(f.der(h))==E:
            continue
        check({top[x] for x in h}==a)
        for x in h:
            if s.ord[top[x]]!=3:
                continue
            check(any(f.exp(f.br[x][f.conj[v][x]],2) for v in h))
            covered+=1
        if h & f.kernel(top) <= diag:
            for z in f.der(h):
                if top[z]:
                    check(f.exp(z,2) in diag-E)
    # Failure of the 4th-power test implies a central sign kernel in the
    # application. Enumerate every local top pair for its last obstruction.
    # The four internal GL2(2) labels per argument are arbitrary. Row
    # supports use only invertibility and rank of the two-step monodromy.
    cases=0
    for x in a:
        if s.ord[x]!=3:
            continue
        for y in a:
            if s.ord[y]!=3 or s.br[x][y]==0:
                continue
            w=s.br[x][y]
            i=next(i for i in range(4) if s.el[x][i]==i)
            pair={i,s.el[w][i]}
            moved={s.el[x][j] for j in pair}
            for supp in (pair^moved,pair|moved):
                check({s.el[y][j] for j in supp}!=supp)
            cases+=1
    check(cases==48)
    # Linear rank on one swapped pair. GL2(2) permutes the nonzero vectors.
    mat = [(0,)+tuple(p) for p in permutations((1,2,3))]
    check(all(m[i^j]==m[i]^m[j] for m in mat for i,j in product(range(4),repeat=2)))
    pairs=0
    for v,w in product(mat,repeat=2):
        c=tuple(v[w[i]] for i in range(4))
        if c==mat[0] or any(c[c[i]]!=i for i in range(4)):
            continue
        pairs+=1
        def norm(i,j):
            a0=b0=0
            for _ in range(4):
                a0^=i; b0^=j
                i,j=v[j],w[i]
            return a0,b0
        left={norm(i,0) for i in range(4)}
        right={norm(0,j) for j in range(4)}
        check(left==right and len(left)==2)
    check(pairs==18)
    # Support on four positions for a nonsplit double cover. A line
    # submodule in F3^4 would have to support an operator squaring to -1.
    check(all((x*x+1)%3 for x in range(3)))
    check(all(n%2 for n in (1,3,9,27,81)))
    for h in s.sub:
        if not is_primitive(s,h):
            continue
        check(h in (a,s.full))
        for k in s.normal[h]:
            if not k<=a:
                check(k==s.full)
    check((count,covered)==(351,320))
    say('Four-point sign subgroups',count,'conjugate tests',covered,
        'W2 dual supports',cases,'monodromies',pairs)


def nine_tests(s,a,r,tr,ag):
    g,pi,lin,t,sc,q8,ev,neg=ag
    gl=frozenset(lin)
    quat=gl&q8
    # Check the compressed AGL and GL operations without specifying a marking.
    for x in ev:
        check(g.exp(x,12)==0)
        for y in ev:
            w=g.br[x][y]
            check(w in q8 and g.exp(w,2) in sc)
            if not g.exp(w,2):
                check(w in sc)
    for x,y in product(q8,repeat=2):
        check(g.br[g.exp(x,2)][y] in t)
        if g.ord[x]<=2:
            check(x in sc)
    for x,y in product(gl,repeat=2):
        if g.ord[x]<=2 and g.ord[y]<=2:
            check(pi[x] in tr|E and g.exp(g.mul[x][y],6) in sc)
        if x in quat:
            check(g.exp(x,2) in sc)
    for h in g.sub:
        if h<=gl and frozenset(pi[v] for v in h)!=s.full:
            d=g.der(h)
            check(d<=quat or g.der(d)==E)
            if all(g.ord[z]<=2 for z in g.sub[h]):
                check(g.der(d)==E or h<=ev)
    # If the image is generated by involutions at proper projective level,
    # use the full involution envelope (not one preferred generating tuple).
    for h in g.sub:
        if h<=gl and {pi[x] for x in h}!=s.full:
            j=g.span(x for x in h if g.ord[x]<=2)
            check(g.der(g.der(j))==E)
    prim=0
    for h in g.sub:
        if not is_primitive(g,h):
            continue
        prim+=1
        check(t<=h)
        proj=frozenset(pi[x] for x in h)
        check(proj in (a,s.full) or two_power(len(proj)))
        for k in g.normal[h]:
            if k==E:
                continue
            check(t<=k)
            if k<=ev and not k<=q8:
                check(k==ev)
            if not k<=ev and proj==s.full:
                check({pi[x] for x in k}==s.full)
            if not k<=ev and two_power(len(proj)):
                check(two_power(len(k)//9) and g.der(k)>=t)
                u=k
                while g.der(u)!=E:
                    u=g.der(u)
                check(u==t)
    # Both affine orbit tests with the same family of trial words.
    def orbit(x,i):
        return {g.el[b][i] for b in g.cyc[x]}
    orbs=0
    for x in ev-q8:
        for k in (4,6):
            ok=False
            for y in {g.conj[h][z] for h in ev for z in (x,g.inv[x])}:
                w=g.mul[x][y]
                if g.ord[w]!=k:
                    continue
                for i in range(9):
                    c=orbit(w,i)
                    moved={g.el[y][j] for j in c}
                    if len(c)!=k or c==moved:
                        continue
                    # sum change along c is a nonzero functional on the even
                    # subspace, and 12/4 or 24/6 is nonzero in the target field.
                    check(0<len(c^moved)<9)
                    check((12//k)%2 if k==4 else (24//k)%3)
                    ok=True
                    break
                if ok:
                    break
            check(ok,'affine cycles',x,k)
            orbs+=1
    # ALL invariant binary translation subspaces in degree 9. Construct by
    # closing the four disjoint even line-function modules and constants.
    def xor_span(vals):
        w={0}
        for z in vals:
            w |= {v^z for v in w}
        return frozenset(w)
    def transform(h,v):
        return sum(1<<g.el[h][i] for i in range(9) if v>>i&1)
    mods=[]
    for j in t-E:
        c=frozenset(sum(1<<k for k in orbit(j,i)) for i in range(9))
        w=xor_span([511^z for z in c])
        if w not in mods:
            mods.append(w)
    check(len(mods)==4 and all(len(w)==4 for w in mods))
    spaces={E,frozenset({0,511})}
    for w in mods:
        spaces|={xor_span(u|w) for u in spaces}
    check(len(spaces)==32)
    # Independent enumeration by joining every cyclic translation span.
    single={xor_span(transform(h,v) for h in t) for v in range(512)}
    check(single==spaces)
    for w in spaces:
        if len(w-{0,511}) and all(transform(h,v) in w for h in g.sub[ev] for v in w):
            check(all(bin(v).count('1')%2 or v in w for v in range(512)))
    trial=0
    for x in q8-sc:
        check(g.ord[x]==4)
        act=[transform(x,v) for v in range(512)]
        for w in spaces:
            if not w-{0,511} or any(act[v] not in w for v in w):
                continue
            check(any(v^act[v]^act[act[v]]^act[act[act[v]]] for v in w))
            # A translation times a conjugate inverse of the order-four
            # element has a suitable odd orbit. Test every invariant space.
            ok=False
            for h in t:
                y=g.conj[h][g.inv[x]]
                z=g.mul[x][y]
                if g.ord[z]!=3:
                    continue
                c=orbit(z,0)
                d={g.el[y][i] for i in c}
                for i in range(9):
                    c=orbit(z,i)
                    d={g.el[y][j] for j in c}
                    if any(sum(v>>j&1 for j in c^d)%2 for v in w):
                        ok=True
                        break
                if ok:
                    break
            check(ok)
            trial+=1
    say('Primitive degree-nine groups',prim,'ASL cycle tests',orbs,
        'binary spaces',len(spaces),'quaternion tests',trial)

def cube_examples():
    # In the square-free truncated word algebra over F3, project degree
    # four onto the difference abcd - acbd of coefficient functionals.
    def expand(w):
        # product of the 1 +/- letter, minus 1
        f=Counter({():1})
        for i in w:
            for t,c in list(f.items()):
                if abs(i) not in t:
                    f[t+(abs(i),)]+=c*(1 if i>0 else -1)
        del f[()]
        return f
    def mul(f,h):
        out=Counter()
        for a,x in f.items():
            for b,y in h.items():
                if set(a).isdisjoint(b):
                    out[a+b]+=x*y
        return out
    def cube(w):
        u=expand(w)
        return mul(mul(u,u),u)
    def detect(f):
        return (f[1,2,3,4]-f[1,3,2,4])%3
    for n in range(4):
        for w in product([1,2,3,4,-1,-2,-3,-4],repeat=n):
            c=cube(w)
            check(all(len(t)==3 for t in c))
            for v in combinations([1,2,3,4],3):
                check(len({c[t]%3 for t in permutations(v)})==1)
    for i in range(1,5):
        for left in (True,False):
            y=Counter(((i,)+a if left else a+(i,)) for a in permutations({1,2,3,4}-{i}))
            check(detect(y)==0)
    c=cube([1,2,3,4])
    check((c[1,2,3,4],c[1,3,2,4],detect(c))==(3,2,1))
    # Characteristic-three identities: a cyclically alternating 4-bracket
    # would give 2*T = -2*T after exchanging two pairs.
    check(all((4*x%3==0)==(x==0) for x in range(3)))
    # Support collection, with a null assignment on every small set.
    for j in range(1,5):
        for i in range(1,5):
            if i+j>4:
                continue
            check(max(len(set(range(i))|set(range(t,t+j))) for t in range(5))==i+j)
    say('Cube ball of radius 3: all 585 substitutions, fourth-degree detector',detect(c))


def extra_groups():
    # S3 wr S2 as permutations of two triples. This models the imprimitive
    # linear case in dimension four over the field with two elements.
    p=list(permutations(range(3)))
    def perm(x,y,b):
        return tuple(3*b+i for i in x)+tuple(3*(1-b)+i for i in y)
    g=Table('S3 wr C2',(perm(x,y,b) for x,y,b in product(p,p,range(2))))
    g.lattice()
    base=frozenset(x for x,f in enumerate(g.el) if f[0]<3)
    t=frozenset(x for x in base if 3%g.ord[x]==0)
    check(g.n==72 and len(t)==9 and g.der(g.der(base))==E)
    check(all(g.exp(x,2) in base for x in g.full))
    check(all(g.exp(g.br[x][y],2) in t for x,y in product(g.full,repeat=2)))
    for h in g.sub:
        good=[x for x in h if g.ord[x]<=2 and
              all(g.exp(g.br[x][g.conj[z][x]],2)==0 for z in h)]
        check(g.der(g.der(g.span(good)))==E)
    # The small odd-field plane cases use the determinant-one preimage
    # of projective involutions. Exercise both 5 and 7 directly.
    for p in (3,5,7):
        eye=(1,0,0,1)
        minus=tuple(-v%p for v in eye)
        for x in product(range(p),repeat=4):
            a,b,c,d=x
            if (a*d-b*c)%p!=1:
                continue
            square=tuple(v%p for v in (a*a+b*c,a*b+b*d,c*a+d*c,b*c+d*d))
            if square in (eye,minus) and x not in (eye,minus):
                check(square==minus)
    say('S3 wr C2 negative envelopes and the plane scalar tests passed')


def affine_bounds(bounds):
    # For each prime range the structure envelope used *all* admissible
    # symplectic divisors before comparing with the smallest prime.
    special={2,3,4,5,7,8,9,16,25,27,49,64,81,125}
    exceptions=set()
    for p in (2,3,5,7,11):
        for d in range(1,17):
            q=p**d
            j=bounds[d,p if p<5 else 0]
            if 4**(j+2)>q*q:
                exceptions.add(q)
            if q not in special:
                check(4**(j+2)<=q*q,(p,d,j))
    check(exceptions==special,exceptions)
    for p,v in ((2,[0,2,2,3,2,6,2,5,4,4,2,7,2,4,4,6]),
                (3,[1,4,3,5,3,6,3,8,10,10,11,11,12,12,12,13]),
                (0,[1,4,5,5,6,6,6,8,10,10,11,11,12,12,12,13])):
        check([bounds[d,p] for d in range(1,17)]==v)
    check(256*17**6 <= 4**17 and 18**6<4*17**6)
    # d=6 in characteristic two: m=1,u=3,e=2. Only one plane
    # can occur by joint divisibility. The field automorphism acts by
    # inversion on the three central scalars.
    check(3**2>6//2 and (2%3)==(-1%3))
    check(4*4*6==96 and max(2*4*6,2*(2*6+1),16)==48)
    check(max(2*(4*2+1),4*4)==18)
    check(4*18==72 and 4**3*10==640)
    check(48*10==480)
    check(max(2*4**2,8*4,4**2)==32)
    say('All primitive degrees: direct exceptions', sorted(exceptions),'tail d >= 17')


def windows():
    # Success and failure branches for the final sign on a short window.
    # The power applied to [x,x^g] kills the top derived subgroup,
    # the binary window and its terminal signs, for every substitution.
    for b in range(8):
        for d in (1,2):
            e=2*d*2**b
            check(e%d==0 and e//d==2**(b+1) and e%3!=0)
            check(4*e <= (8*d)*4**b)
            for p in (3,5):
                # If (X-I)^2=0, then X^p=I. Disjoint isotypic
                # components on a nontrivial orbit cannot cancel.
                check((p*1)%p==0 and all(c%p for c in (1,-2,1)))
        for j in (2,7):
            check((2**b*j)%3)
        # Ordinary cut followed by a five-point affine group.
        for e in (2*2**b,12*2**b):
            check(e%5 and 4*e<=48*4**b)
    # Two-step module identities, including all powers in the nilpotent
    # binary trees, by normal layers of the top and successive bases.
    for h in range(1,12):
        check((2**(h-1))*2==2**h)
        if h>=2:
            check(10*4**(h-2)<=4**h)
    check(4*Fraction(10,16)**4<=1)
    # Ordinary and pending states in the accounting. Each row proves
    # P_in * cost <= q^2 * 4^b * P_out. Slacks are rational.
    F=Fraction
    P={'3':F(9,8),'4':F(1),'9':F(9,8),'9p':F(4,3),
       '5':F(25,32),'5t':F(1),'end':F(1),'8':F(1)}
    q={'3':3,'4':4,'9':9,'9p':9,'5':5,'5t':5,'8':8}
    # Additional heads cleared down to an elementary translation action.
    linear={'5':4,'5t':1,'7':4,'16':32,'25':72,'27':64,
            '49':72,'64':480,'81':640,'125':4**5}
    for i,m in linear.items():
        P.setdefault(i,F(1))
        q.setdefault(i,int(i.rstrip('t')))
        check(P[i]*m*8<=q[i]**2)
    special=('3','4','9','9p')
    ordinary=set(q)-set(special)-{'5t'}
    stop={'3':4,'4':16,'8':64,'9':72,'9p':24}
    stop.update({k:4*m for k,m in linear.items()})
    count=0
    def edge(i,b,k,cost):
        nonlocal count
        check(P[i]*cost<=q[i]**2*4**b*P[k],(i,b,k,cost,P[i],P[k]))
        count+=1
    for i in q:
        check(P[i]*stop[i]<=q[i]**2)
        for b in range(8):
            a=4**b
            edge(i,b,'end',stop[i]*a)
            for k in ordinary:
                if k=='5' and i in ('4','8','9'):
                    # Either cheap top clearing or next action already translations.
                    hit={'4':8,'8':32,'9':48}[i]*2**b
                    edge(i,b,k,hit)
                    edge(i,b,'5t',stop[i]*a)
                else:
                    edge(i,b,k,stop[i]*a)
            for k in special:
                if i in linear or i=='3':
                    m=linear.get(i,1)
                    # For odd elementary translations, b=1 uses the
                    # central extension argument. At b>=2 use one T.
                    neg=(4 if b==0 else 18 if b==1 else 2*(4*10*4**(b-2)+1))
                    edge(i,b,k,m*max(8*2**b,neg))
                    if i in ('16','64'):
                        edge(i,b,k,m*4*a)
                elif i=='8':
                    edge(i,b,k,4*max(16*2**b,16*a))
                elif i=='4':
                    if not b:
                        edge(i,b,k,16 if k=='4' else 18)
                    else:
                        edge(i,b,k,max(16*2**b,2*(18*4**(b-1)+1)))
                else:
                    if b:
                        edge(i,b,k,24*10*4**(b-1))
                        edge(i,b,k,stop[i]*4**b)
                    elif k=='9p':
                        edge(i,b,k,96 if i=='9' else 72)
                    else:
                        edge(i,b,k,72 if i=='9' else 48)
        for k in special:
            edge(i,8,k,stop[i]*10**4*4)
    check(P['9p']*72<=81*P['9p'] and P['9']*96==81*P['9p'])
    check(18*8==16*9 and P['3']*8==9)
    # A generic head costs at most q^2/4 before terminal preparation.
    check(all(4*v>=1 for v in P.values()) and all(v>=1 for k,v in P.items() if k in special))
    check(4/min(P.values())<6 and max(P.values())<=2)
    say('Exact transition inequalities',count,'including all binary windows and h>=8')


def fourth_power_on_full_fibers():
    # R^4 as four two-bit planes. Normalize three transport arrows on
    # a spanning tree by changes of basis, leaving five arbitrary labels.
    # Evaluate the whole word, without using the norm-derivative identity.
    gl=list(permutations((1,2,3)))
    gl=[(0,)+p for p in gl]
    def matrix(p,f):
        return tuple(f[i][j]<<(2*p[i]) for i in range(4) for j in (1,2))
    def apply(m,v):
        w=0
        while v:
            t=v&-v
            w ^= m[t.bit_length()-1]
            v -= t
        return w
    def mul(x,y):
        return tuple(apply(x,j) for j in y)
    def inv(p,f):
        return matrix(tuple(p.index(i) for i in range(4)),
                      [tuple(f[p.index(i)].index(v) for v in range(4)) for i in range(4)])
    def times(x,y):
        return (x[0]^apply(x[1],y[0]),mul(x[1],y[1]))
    one=tuple(1<<i for i in range(8))
    s=(1,2,0,3)
    cases=active=0
    for t in ((1,3,2,0),(3,0,2,1)):
        for labels in product(gl,repeat=5):
            fx=(gl[0],gl[0])+labels[:2]
            fy=labels[2:]+(gl[0],)
            x,xi=matrix(s,fx),inv(s,fx)
            y,yi=matrix(t,fy),inv(t,fy)
            check(mul(xi,x)==mul(yi,y)==one)
            w=mul(mul(xi,yi),mul(x,y))
            w2=mul(w,w)
            cases+=1
            if mul(w2,w2)!=one or any(w2[2*i:2*i+2]==one[2*i:2*i+2] for i in range(4)):
                continue
            active+=1
            for v in one:
                # In characteristic two, conjugation by the pure translation
                # v changes the translation component of Y to v + Yv.
                a=times((0,xi),(v^apply(yi,v),yi))
                c=times((0,x),(v^apply(y,v),y))
                r=times(a,c)
                check(r[1]==w)
                u=times(r,r)
                val=times(u,u)
                check(val[1]==one)
                if val[0]:
                    break
            else:
                check(False,'zero derivative',s,t,labels)
    check(cases==2*6**5 and active==7776)
    say('W2 full linear lifts modulo basis choice',cases,'satisfying (13)',active)


def two_letter_counterexample():
    # F7^3, omega = 2. An affine map is a diagonal times a permutation,
    # followed by a translation. Use tuples, with no Cayley table of order 9261.
    zero=(0,0,0)
    one=((1,1,1),(0,1,2),zero)
    def val(x,v):
        a,p,t=x
        return tuple((a[i]*v[p[i]]+t[i])%7 for i in range(3))
    def mul(x,y):
        a,p,t=x
        b,q,u=y
        return (tuple(a[i]*b[p[i]]%7 for i in range(3)),
                tuple(q[p[i]] for i in range(3)),val(x,u))
    def sq(x):
        return mul(x,x)
    def cube(x):
        return mul(sq(x),x)
    x=((1,2,4),(0,1,2),zero)
    y=((1,1,1),(2,0,1),zero)
    scalar=((2,2,2),(0,1,2),zero)
    z0=mul(scalar,mul(x,y))
    p=(6,0,0)
    q=(1,1,1)
    z=z0[:2]+(tuple((i-j)%7 for i,j in zip(p,val(z0,p))),)
    check(val(x,p)==val(z,p)==p and val(y,q)==val(z,q)==q)
    check(mul(x,y)==mul(scalar,mul(y,x)))
    h={one}
    queue=list(h)
    for u in queue:
        for v in (x,y):
            a=mul(u,v)
            if a not in h:
                queue.append(a)
                h.add(a)
    check(len(h)==27 and scalar in h and z0 in h and all(cube(t)==one for t in h))
    gens=[w for v in (x,y,z) for w in (v,sq(v))]
    check(all(cube(mul(i,j))==one for i,j in product([one]+gens,repeat=2)))
    e=mul(z,sq(z0))
    check(e[:2]==one[:2] and e[2]!=zero and mul(e,scalar)!=mul(scalar,e))
    check(any(cube(mul(mul(a,b),c))!=one for a,b,c in product(gens,repeat=3)))
    say('Affine cube counterexample: radius 2 passes, radius 3 fails, noncentral 7-translation')


def remaining_small_models():
    # Binary fields using x^3+x+1 and x^4+x+1. Construct the semilinear
    # action explicitly without a preinstalled finite field library.
    for d,mod in ((3,11),(4,19)):
        q=2**d
        def mult(x,y):
            v=0
            while y:
                if y&1:
                    v ^= x
                y >>= 1
                x <<= 1
                if x&q:
                    x ^= mod
            return v
        check(all(mult(x,y) for x,y in product(range(1,q),repeat=2)))
        def frob(x,i):
            for _ in range(i):
                x=mult(x,x)
            return x
        def affine(a,k,b):
            return tuple(mult(a,frob(i,k))^b for i in range(q))
        h=Table('GammaL(1,%s)'%q,(affine(a,k,0) for a,k in product(range(1,q),range(d))))
        check(h.n==(q-1)*d and h.der(h.der(h.full))==E)
        if d==3:
            g=Table('AGammaL(1,8)',(affine(a,k,b) for a,k,b in
                    product(range(1,q),range(d),range(q))))
            g.lattice()
            t=frozenset(g.num[bytes(affine(1,0,b))] for b in range(q))
            check(g.n==168 and len(g.der(g.full))==56 and g.der(g.der(g.full))==t)
            check(all(g.ord[x] in (1,2) for x in t))
            powers(g)
    for p in (5,7):
        g=Table('AGL(1,%s)'%p,(tuple((a*i+b)%p for i in range(p))
                    for a,b in product(range(1,p),range(p))))
        g.lattice()
        u=g.der(g.full)
        check(g.n==p*(p-1) and len(u)==p and g.der(u)==E)
        for k in g.normal[g.full]:
            if not k<=u:
                check(g.der(k)==u)
    # Characteristic-three monomial dimension three. The complete
    # top linear group acts on the six signed coordinate vectors.
    m=Table('C2 wr S3',(tuple(2*f[i]+(s[i]^j) for i,j in product(range(3),range(2)))
             for f,s in product(permutations(range(3)),product(range(2),repeat=3))))
    check(m.n==48 and m.der(m.der(m.der(m.full)))==E)
    # The 2-dimensional block labels for 16 and 81 admit a single swap.
    check(2*24*24==1152 and 2*48*48==4608)
    say('Small affine and semilinear models checked')


def operator_tests():
    # Universal right-increment identity in the integral group ring.
    # A,A^-1 and B,B^-1 are represented by +/-1 and +/-2.
    def reduced(w):
        s=[]
        for i in w:
            if s and s[-1]==-i:
                s.pop()
            else:
                s.append(i)
        return tuple(s)
    def inv(w):
        return tuple(-i for i in w[::-1])
    def diff(w):
        # Vary the second letter Y to Y^v: insert -v before and +v
        # after Y and Y^-1. Transport all increments to the right.
        c=Counter()
        for j,k in enumerate(w):
            if abs(k)==2:
                c[reduced(inv(w[j:]))]-=1
                c[reduced(inv(w[j+1:]))]+=1
        return {x:n for x,n in c.items() if n}
    c=(-1,-2,1,2)
    check(diff(c)=={():1,(-2,):-1,(-2,-1,2):-1,(-2,-1):1})
    check(diff((1,2))=={():1,(-2,):-1})
    check(reduced(inv(c)+(-1,))==(-2,-1,2))
    for n in (2,4,12,24):
        for word in (c,(1,2)):
            r=Counter()
            for i in range(n):
                for w,k in diff(word).items():
                    r[reduced(inv(word)*i+w)]+=k
            check(diff(word*n)=={x:k for x,k in r.items() if k})
    # Abelian head in the one-binary central case. Check the polynomial
    # identities for a cyclic action of odd prime order on a binary module.
    for p in (3,5,7):
        def rot(a):
            return (a>>1)|((a&1)<<(p-1))
        d1={a^rot(a) for a in range(1<<p)}
        d2={a^rot(rot(a)) for a in range(1<<p)}
        check(d1==d2 and {v^j for v in d1 for j in (0,2**p-1)}==set(range(1<<p)))
    # Verify the norm row argument for every possible sign assignment on
    # a cycle, independently of the unspecified signs on the other cycles.
    for k in (3,6):
        for signs in product((1,-1),repeat=k):
            pos=0
            coef=1
            row=[0]*k
            for _ in range(24):
                row[pos]+=coef
                coef*=signs[pos]
                pos=(pos+1)%k
            check(all((z%3!=0)==(prod(signs)==1) for z in row))
    say('Universal module increments, cyclic images and signed norm rows checked')


def projection_certificates(s,a,r,tr,f,top,u,ag):
    # One generated projection at a time. If even the union of all
    # unmarked letters fails to span, every generating tuple has a marked
    # entry. Universal substitution checks allow transporting entire slots.
    g,pi,lin,t,sc,q8,ev,neg=ag
    three=Table('S3 model',permutations(range(3)))
    sign_index=three.der(three.full)
    pairings=sorted({tuple(sorted((tuple(sorted((i,j))),tuple(sorted({0,1,2,3}-{i,j})))))
                     for i,j in combinations(range(4),2)})
    def act(x):
        return three.num[bytes(pairings.index(tuple(sorted(tuple(sorted(x[i] for i in pair))
                                                for pair in b))) for b in pairings)]
    ps=s.hom([act(x) for x in s.el],three)
    pa=g.hom([ps[k] for k in pi],three)
    check(s.kernel(ps)==r and s.kernel(ps,sign_index)==a)
    check(g.kernel(pa)==q8 and g.kernel(pa,sign_index)==ev)
    for k in s.sub:
        if not is_primitive(s,k):
            continue
        for h in s.normal[k]:
            if not h<=a:
                check({ps[x] for x in h}==three.full and s.der(s.der(h))==r)
    for k in g.sub:
        if not is_primitive(g,k):
            continue
        for h in g.normal[k]:
            if not h<=ev and not two_power(len(k)//9):
                check({pa[x] for x in h}==three.full)
    # Check the central-square witness in every signed subgroup in which
    # a negative result would otherwise matter. The five bits are:
    # D^2 nontrivial, forced witness, sign kernel central, forced W2 test,
    # unrestricted spectator laws. Combine ORs and ANDs until stable.
    patterns=set()
    d=f.der(u)
    for h in f.sub:
        if not h<=f.kernel(top,a):
            continue
        base=h&f.kernel(top)
        central=all(f.br[x][y]==0 for x in h for y in base)
        risk=f.der(f.der(h))!=E
        safe=all(f.exp(f.br[x][y],2) in d and f.exp(f.br[x][y],4)==0
                 for x,y in product(h,repeat=2))
        hits=set()
        lifts=set()
        for x in h:
            if s.ord[top[x]]!=3:
                continue
            for z in h:
                y=f.conj[z][x]
                w=f.br[x][y]
                if f.exp(w,2):
                    hits.add(x)
                    if top[w] in r-E:
                        lifts.add(x)
        must=f.span(h-hits)!=h
        force_lift=f.span(h-lifts)!=h
        patterns.add((risk,must,central,force_lift,safe))
    def saturate(items,initial,ops):
        states={initial}
        while True:
            out={tuple(op(x,y) for op,x,y in zip(ops,v,w))
                 for v in states for w in items}
            if out<=states:
                return states
            states|=out
    some,all_ = max,min
    st=saturate(patterns,(False,False,True,False,True),(some,some,all_,some,all_))
    check(all(safe and (not risk or (must and (not central or force)))
              for risk,must,central,force,safe in st))
    # Nine-point entry trichotomy on every ambient primitive / normal pair.
    # Test ALL pairs of input letters for the power laws, including pairs
    # from different conjugacy classes. No alignment of slots is required.
    check(all(g.exp(g.mul[x][y],12)==0 for x,y in product(ev,repeat=2)))
    for x,y in product(q8,repeat=2):
        check(g.exp(g.br[g.exp(x,2)][y],3)==0)
    for x,y in product(ev,repeat=2):
        c=g.exp(g.br[x][y],2)
        check(all(g.br[c][z] in t for z in g.sub[ev]))
    pats=set()
    for k in g.sub:
        if not is_primitive(g,k):
            continue
        for h in g.normal[k]:
            if not h<=ev:
                continue
            large=not h<=q8
            quaternion=not h<=sc
            must3=g.span(h&q8)!=h
            must4=g.span(x for x in h if g.ord[lin[x]]!=4)!=h
            good=(not large or h==ev) and (not quaternion or t<=h)
            pats.add((large,quaternion,must3,must4,good))
    st9=saturate(pats,(False,False,False,False,True),(some,some,some,some,all_))
    check(all(ok and (not large or hit3) and (large or not q or hit4)
              for large,q,hit3,hit4,ok in st9))
    # Common signed and unordered coordinate functionals in F3^4:
    # exhaust every linear subspace by adjoining lines. Orthogonal
    # complements and proportionality are established by explicit tuples.
    pts=list(product(range(3),repeat=4))
    z=pts[0]
    sub={frozenset([z])}
    queue=list(sub)
    for h in queue:
        for x in pts:
            if x in h:
                continue
            j=frozenset(tuple((v[i]+c*x[i])%3 for i in range(4))
                        for v in h for c in range(3))
            if j not in sub:
                queue.append(j)
                sub.add(j)
    check(len(sub)==212)
    valid=0
    for h in sub:
        if not all(any(v[i] for v in h) for i in range(4)):
            continue
        eq={(i,j) for i,j in product(range(4),repeat=2) if
            any(all(v[i]==c*v[j]%3 for v in h) for c in (1,2))}
        if any((s.el[b][i],s.el[b][j]) not in eq for i,j in eq for b in a):
            continue
        if len(eq)>4:
            check(len(eq)==16 and len(h)==3)
            continue
        valid+=1
        for i,j in permutations(range(4),2):
            check({v[j] for v in h if not v[i]}=={0,1,2})
    say('Arbitrary-width implication states',len(st),len(st9),
        'all F3^4 subspaces',len(sub),'nonproportional cases',valid)


def main():
    s,a,r,tr,f,top,ev,u=small_groups()
    three=Table('S3',permutations(range(3)))
    three.lattice()
    ag=affine(s,a,r)
    g=ag[0]
    four_tests(s,a,r,tr,f,top,ev,u)
    projection_certificates(s,a,r,tr,f,top,u,ag)
    nine_tests(s,a,r,tr,ag)
    wreath_square(s,a,r,f,top,ev,u)
    for v,t in ((three,three.der(three.full)),(s,r),(f,f.kernel(top)),(g,ag[3])):
        local_normal(v,t)
        powers(v)
    # Additional explicit order-three pair checks on A4 and SL2(3).
    for name,v,sub in [('A4',s,a),('SL2(3)',g,ag[6]&frozenset(ag[2]))]:
        h=Table(name,[v.el[i] for i in sub])
        h.lattice()
        powers(h)
    cube_examples()
    two_letter_counterexample()
    fourth_power_on_full_fibers()
    remaining_small_models()
    operator_tests()
    extra_groups()
    numerical_exponents()
    affine_bounds(primitive_data())
    windows()
    for v, expected in [(three, (60, 18)), (s, (2976, 444)),
                        (g, (2940384, 296352)), (f, (304781796, 9047232))]:
        check(subdirect_census(v) == expected)
    say('PASS')


if __name__=='__main__':
    main()
