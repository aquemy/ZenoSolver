"""Exact products over supplied modular intervals, with square-root blocking.

The represented leaves are x_j=z+d*((c*j+t) % m), 0<=j<r, optionally
restricted to a closed physical-value interval. This is not a factorer or a
method for discovering a useful support. Repeated leaves retain multiplicity.

The structural bound uses fast monic polynomial arithmetic. The default
carry-safe packed-Python backend is exact but does not promise quasi-linear
integer multiplication. An optional installed python-flint backend accelerates
polynomial multiplication; both use the same division-free Newton/remainder
implementation and never invert a nonunit modulo n.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from math import gcd, isqrt


def _need(ok, message):
    if not ok:
        raise ValueError(message)


def _integer(value):
    return type(value) is int


def _ceildiv(a, b):
    return -((-a)//b)


def _trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a or [0]


class _Arithmetic:
    def __init__(self, n, backend, work):
        self.n, self.backend, self.work = n, backend, work
        self.context = None
        if backend == 'flint':
            try:
                from flint import fmpz_mod_poly_ctx
            except ImportError as error:
                raise RuntimeError('flint backend requires an installed python-flint') from error
            self.context = fmpz_mod_poly_ctx(n)

    def multiply(self, a, b):
        n, work = self.n, self.work
        size = len(a)+len(b)-1
        work['polynomial_products'] += 1
        work['polynomial_coefficient_visits'] += len(a)+len(b)+size
        work['maximum_polynomial_degree'] = max(work['maximum_polynomial_degree'], size-1)
        if self.context is not None:
            values = [int(v) for v in self.context(a)*self.context(b)]
            return values+[0]*(size-len(values))
        # One byte field exceeds every unreduced convolution coefficient.
        width = max(1, (min(len(a), len(b))*(n-1)**2).bit_length()+7)//8
        first = int.from_bytes(b''.join(v.to_bytes(width, 'little') for v in a), 'little')
        second = int.from_bytes(b''.join(v.to_bytes(width, 'little') for v in b), 'little')
        product = first*second
        work['packed_input_bits'] += first.bit_length()+second.bit_length()
        work['maximum_packed_bits'] = max(work['maximum_packed_bits'], first.bit_length(),
                                          second.bit_length(), product.bit_length())
        data = product.to_bytes(size*width, 'little')
        return [int.from_bytes(data[i*width:(i+1)*width], 'little') % n for i in range(size)]

    def remainder(self, a, b):
        """Reverse a monic divisor, whose series constant is exactly one."""
        work, n = self.work, self.n
        work['monic_remainders'] += 1
        a = _trim(list(a))
        if len(a) < len(b):
            return a
        if len(b) == 1:
            return [0]
        length = len(a)-len(b)+1
        reverse, inverse = list(reversed(b)), [1]
        while len(inverse) < length:
            size = min(length, 2*len(inverse))
            p = self.multiply(reverse[:size], inverse)[:size]
            correction = [((2 if i == 0 else 0)-(p[i] if i < len(p) else 0)) % n
                          for i in range(size)]
            inverse = self.multiply(inverse, correction)[:size]
            work['newton_steps'] += 1
            work['coefficient_additions'] += size
        qrev = self.multiply(list(reversed(a))[:length], inverse)[:length]
        product = self.multiply(b, list(reversed(qrev)))
        work['coefficient_additions'] += len(b)-1
        return _trim([(a[i]-product[i]) % n for i in range(len(b)-1)])

    def evaluate(self, polynomial, points):
        """Monic multipoint evaluation, including repeated query points."""
        if not points:
            return []
        n, work = self.n, self.work
        work['multipoint_calls'] += 1
        work['evaluation_points'] += len(points)
        levels = [[[-v % n, 1] for v in points]]
        while len(levels[-1]) > 1:
            old = levels[-1]
            levels.append([self.multiply(old[i], old[i+1]) if i+1 < len(old) else old[i]
                           for i in range(0, len(old), 2)])
        residues = [self.remainder(polynomial, levels[-1][0])]
        for level in reversed(levels[:-1]):
            residues = [self.remainder(residues[i//2], divisor) for i, divisor in enumerate(level)]
        return [value[0] for value in residues]


def _validate(n, m, c, t, r, z, d, clip, block_size, backend):
    _need(all(_integer(v) for v in (n, m, c, t, r, z, d)), 'integer parameters required')
    _need(n >= 2 and m >= 1 and r >= 0, 'invalid modulus or index count')
    _need(backend in ('python', 'flint') and type(backend) is str, 'unknown backend')
    _need(block_size is None or (_integer(block_size) and block_size >= 1), 'invalid block size')
    _need(clip is None or (type(clip) in (tuple, list) and len(clip) == 2
          and all(_integer(v) for v in clip) and clip[0] <= clip[1]), 'invalid physical clip')


def _coordinate_clip(m, z, d, clip):
    low, high = 0, m-1
    if clip is not None:
        left, right = clip
        if d > 0:
            low, high = max(low, _ceildiv(left-z, d)), min(high, (right-z)//d)
        elif d < 0:
            low, high = max(low, _ceildiv(z-right, -d)), min(high, (z-left)//(-d))
        elif not left <= z <= right:
            return 1, 0
    return low, high


def _compute(n, m, c, t, r, z, d, low, high, h, arithmetic, work):
    """Return exact block products/counts; only h residues are explicitly built."""
    if not r or low > high:
        return [], [], []
    blocks, tail = divmod(r, h)
    base = sorted((c*i) % m for i in range(h))
    work['base_residues'] += h
    work['residues_sorted'] += h
    work['full_blocks'] += blocks
    work['tail_indices'] += tail
    # A balanced segment tree stores polynomials in X with leaves X+d*w.
    nodes = []
    def build(left, right):
        index = len(nodes)
        nodes.append(None)
        if right-left == 1:
            node = [left, right, -1, -1, [(d*base[left]) % n, 1], []]
        else:
            middle = (left+right)//2
            a, b = build(left, middle), build(middle, right)
            node = [left, right, a, b, arithmetic.multiply(nodes[a][4], nodes[b][4]), []]
        nodes[index] = node
        work['stored_tree_degree'] += right-left
        return index
    build(0, h)
    products, counts = [1]*blocks, [0]*blocks
    work['product_tree_nodes'] += len(nodes)
    def request(index, left, right, block, point):
        start, stop, a, b, polynomial, queries = nodes[index]
        work['range_tree_visits'] += 1
        if right <= start or stop <= left:
            return
        if left <= start and stop <= right:
            queries.append((block, point % n))
            work['canonical_requests'] += 1
            return
        request(a, left, right, block, point)
        request(b, left, right, block, point)
    shift, advance = t % m, (c*h) % m
    work['index_modular_reductions'] += h+2
    for block in range(blocks):
        # Wrap/no-wrap intersections are disjoint even at w=m-shift.
        for wrapped in (0, 1):
            lower = max(0 if not wrapped else m-shift, low-shift+wrapped*m)
            upper = min(m-shift-1 if not wrapped else m-1, high-shift+wrapped*m)
            work['interval_intersections'] += 1
            if lower <= upper:
                left, right = bisect_left(base, lower), bisect_right(base, upper)
                work['binary_searches'] += 2
                counts[block] += right-left
                if left < right:
                    request(0, left, right, block, z+d*(shift-wrapped*m))
        shift = (shift+advance) % m
        work['index_modular_reductions'] += 1
    for start, stop, a, b, polynomial, queries in nodes:
        if queries:
            values = arithmetic.evaluate(polynomial, [point for block, point in queries])
            for (block, point), value in zip(queries, values):
                products[block] = products[block]*value % n
                work['modular_multiplications'] += 1
    starts = [(i*h, h) for i in range(blocks)]
    if tail:
        value, count = 1, 0
        for index in range(blocks*h, r):
            u = (c*index+t) % m
            work['index_modular_reductions'] += 1
            if low <= u <= high:
                value = value*((z+d*u) % n) % n
                count += 1
                work['modular_multiplications'] += 1
        products.append(value); counts.append(count); starts.append((blocks*h, tail))
    return products, counts, starts


def modular_product(n, m, c, t, r, z=0, d=1, *, clip=None, block_size=None, backend='python'):
    """Evaluate the exact selected product; optional GCD recovery is separately scoped."""
    _validate(n, m, c, t, r, z, d, clip, block_size, backend)
    clip = None if clip is None else list(clip)
    h = min(r, block_size or (isqrt(r)+int(isqrt(r)**2 < r))) if r else 0
    low, high = _coordinate_clip(m, z, d, clip)
    work = Counter(input_integer_bits=sum(abs(v).bit_length()+1 for v in (n,m,c,t,r,z,d)),
                   clip_integer_bits=0 if clip is None else sum(abs(v).bit_length()+1 for v in clip),
                   supplied_block_size_bits=0 if block_size is None else block_size.bit_length())
    arithmetic = _Arithmetic(n, backend, work)
    products, counts, starts = _compute(n,m,c,t,r,z,d,low,high,h,arithmetic,work)
    value = 1
    for product in products:
        value = value*product % n
        work['modular_multiplications'] += 1
    divisor = gcd(value, n)
    work['gcd_calls'] += 1
    bounds = sorted((z+d*low, z+d*high)) if low <= high else None
    domain = bounds is None or (1 < bounds[0] and bounds[1] < n)
    factor, status, reason = None, 'coprime', 'unit_product'
    if 1 < divisor < n:
        factor, status, reason = divisor, 'factor', 'product_gcd'
    elif divisor == n:
        status, reason = 'unresolved', 'localization_domain_not_certified'
        if domain:
            for product, (start, length) in zip(products, starts):
                local = gcd(product, n)
                work['gcd_calls'] += 1
                if local == 1:
                    continue
                if local < n:
                    factor, reason = local, 'block_gcd'
                else:
                    for index in range(start, start+length):
                        u = (c*index+t) % m
                        work['localization_indices'] += 1
                        work['index_modular_reductions'] += 1
                        if low <= u <= high:
                            local = gcd(z+d*u, n)
                            work['gcd_calls'] += 1
                            if 1 < local < n:
                                factor, reason = local, 'leaf_gcd'
                                break
                if factor is None:
                    raise RuntimeError('proper physical leaves failed nonunit localization')
                status = 'factor'
                break
    return dict(schema='modular_product_v1', inputs=dict(n=n,m=m,c=c,t=t,r=r,z=z,d=d,clip=clip),
                backend=backend, block_size=h, coordinate_clip=[low,high],
                retained=sum(counts), product=value, gcd=divisor, factor=factor,
                status=status, reason=reason, localization_domain=domain, work=dict(sorted(work.items())))


def verify_result(result, *, backend='python'):
    """Recompute semantic fields with a different blocking, within the same bound.

    This shares monic polynomial primitives, not the chosen block decomposition.
    Work counters are diagnostic metadata: their nonnegative types are checked,
    not their empirical truth. Literal independent controls check the algorithm.
    """
    try:
        keys = {'schema','inputs','backend','block_size','coordinate_clip','retained','product',
                'gcd','factor','status','reason','localization_domain','work'}
        _need(type(result) is dict and set(result) == keys and result['schema'] == 'modular_product_v1', 'schema')
        p = result['inputs']
        _need(type(p) is dict and set(p) == {'n','m','c','t','r','z','d','clip'}, 'inputs')
        _validate(**p, block_size=None, backend=result['backend'])
        n,m,c,t,r,z,d,clip = (p[k] for k in ('n','m','c','t','r','z','d','clip'))
        _need(all(_integer(result[k]) for k in ('block_size','retained','product','gcd')), 'result integers')
        _need(result['block_size'] == 0 if r == 0 else 1 <= result['block_size'] <= r, 'block size')
        _need(type(result['localization_domain']) is bool and type(result['coordinate_clip']) is list
              and len(result['coordinate_clip']) == 2 and all(_integer(v) for v in result['coordinate_clip']), 'clip/domain')
        _need(type(result['work']) is dict and all(type(k) is str and _integer(v) and v >= 0
              for k,v in result['work'].items()), 'work metadata')
        _need(backend in ('python','flint') and type(backend) is str, 'checker backend')
        low,high = _coordinate_clip(m,z,d,clip)
        _need(result['coordinate_clip'] == [low,high], 'coordinate clip mismatch')
        h = min(r, isqrt(r)+1) if r else 0
        if h == result['block_size'] and r > 1:
            h = h-1 if h > 1 else 2
        work = Counter()
        products, counts, starts = _compute(n,m,c,t,r,z,d,low,high,h,_Arithmetic(n,backend,work),work)
        value = 1
        for v in products:
            value = value*v % n
        divisor = gcd(value,n)
        bounds = sorted((z+d*low,z+d*high)) if low <= high else None
        domain = bounds is None or (1 < bounds[0] and bounds[1] < n)
        _need((result['product'],result['gcd'],result['retained'],result['localization_domain'])
              == (value,divisor,sum(counts),domain), 'semantic mismatch')
        factor = result['factor']
        if divisor == 1:
            return factor is None and result['status'] == 'coprime' and result['reason'] == 'unit_product'
        if divisor < n:
            return (_integer(factor) and factor == divisor and result['status'] == 'factor'
                    and result['reason'] == 'product_gcd')
        if factor is not None:
            return (_integer(factor) and 1 < factor < n and n % factor == 0 and divisor % factor == 0
                    and result['status'] == 'factor' and result['reason'] in ('block_gcd','leaf_gcd'))
        return (divisor == n and not domain and result['status'] == 'unresolved'
                and result['reason'] == 'localization_domain_not_certified')
    except (ArithmeticError, KeyError, TypeError, ValueError):
        return False
