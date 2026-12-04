"""Budgeted rounded-clock price potentials for the tight-fill MZT family.

This is a sound certificate generator, not a complete exact-fill solver.
Failure to exclude leaves the arithmetic region open. The caller must establish
that its arithmetic encoding maps every genuine factor to the tight-fill model.
"""
from dataclasses import asdict

from factoring_price_certificate import Piece, Result, validate_pieces, shifted_le


def _integer(value, name, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError(f'{name}: expected integer >= {minimum}')


def generate_tight_fill(durations, landings, target, max_ticks=4096):
    """Generate a budgeted shared scalar price certificate for tight-fill MZT.

    The scalar function is defined through H+max(d), where H=2*target. Round
    each item duration 2*d_i down by a common scale, then run a one-dimensional
    unbounded-packing dynamic program with item weight -(1+d_i). The tick cap
    applies to that entire extended horizon, including failed probes.

    Generation uses O(n*max_ticks) integer operations and O(max_ticks) DP words.
    The shared certificate has O(n+max_ticks) words; checking takes O(n*max_ticks)
    endpoint tests. No completeness, useful factor exclusion, or speedup follows
    from this bound. The identical scalar recurrence is a direct packing filter.
    """
    _integer(landings, 'landings', 1)
    _integer(target, 'target', 1)
    _integer(max_ticks, 'max_ticks', 1)
    if landings % 2 != 1:
        raise ValueError('landings must be odd')
    d = list(durations)
    if not d:
        raise ValueError('at least one duration is required')
    for value in d:
        _integer(value, 'duration', 1)
    if max(d) > target or target >= (landings + 1) * min(d):
        raise ValueError('tight-fill duration hypotheses fail')
    horizon = 2*target
    extended = horizon+max(d)
    scale = max(1, (extended+max_ticks+1)//(max_ticks+1))
    ticks = extended//scale
    if scale > 2*min(d):
        return dict(available=False, reason='tick cap cannot preserve positive items',
                    requested_ticks=max_ticks, minimum_ticks=extended//(2*min(d)))
    items = [(2*duration//scale,-1-duration) for duration in d]
    values = [0]
    relaxations = 0
    for time in range(1,ticks+1):
        best = values[-1]
        for duration,weight in items:
            if duration <= time:
                relaxations += 1
                candidate = values[time-duration]+weight
                if candidate < best:
                    best = candidate
        values.append(best)
    pieces = []
    start,value = 0,values[0]
    for time in range(1,ticks+1):
        if values[time] != value:
            pieces.append(Piece(start,time*scale-1,0,value))
            start,value = time*scale,values[time]
    pieces.append(Piece(start,extended,0,value))
    goal,price = len(d)+1,target+2
    threshold = landings*(target+1)-target
    bound = values[horizon//scale]+landings*price
    return dict(available=True,representation='shared shifted scalar potential',
                durations=d,costs=[target+1-value for value in d],landings=landings,
                target=target,horizon=horizon,passengers=(landings+1)//2,
                planes=1,q=1,threshold=threshold,price=price,
                prices={(a,b):price for i in range(1,goal) for a,b in ((0,i),(i,goal))},
                rho=[0,*([price]*len(d)),2*price],scalar_horizon=extended,
                scalar_potential=pieces,proposed_bound=bound,proposed_exclusion=bound>threshold,
                generation=dict(scale=scale,ticks=ticks,requested_ticks=max_ticks,
                                extended_horizon=extended,stored_values=ticks+1,
                                edge_relaxations=relaxations,total_pieces=len(pieces),
                                max_pieces=len(pieces)))


def _at(pieces,time):
    for piece in pieces:
        if piece.lo <= time <= piece.hi:
            return piece.at(time)
    raise ValueError('time outside scalar potential')


def _shift_clip(pieces,shift,horizon,offset=0):
    output=[]
    for piece in pieces:
        lo,hi=max(0,piece.lo-shift),min(horizon,piece.hi-shift)
        if lo<=hi:
            output.append(Piece(lo,hi,piece.slope,
                                piece.intercept+piece.slope*shift+offset))
    return output


def lift_scalar(certificate):
    """Expand the shared scalar function into the ordinary location potentials.

    Used only for independent cross-checks; materializes O(n*J) pieces.
    """
    p=certificate['scalar_potential']
    h=certificate['horizon']
    return ([_shift_clip(p,0,h)]
            +[_shift_clip(p,d,h) for d in certificate['durations']]
            +[_shift_clip(p,0,h,-certificate['price'])])


def verify_scalar(durations,landings,target,potential):
    """Verify a shared scalar certificate independently of its generation.

    P is nonincreasing, P(0)<=0, and P(t+2d_i)<=P(t)-1-d_i. Lifting via
    V_I(t)=P(t), V_i(t)=P(t+d_i), V_G(t)=P(t)-A gives the exact MZT certificate.
    Route inequalities hold identically for fixed rho=(0,A,...,A,2A).
    """
    _integer(landings,'landings',1)
    _integer(target,'target',1)
    if landings%2!=1:
        raise ValueError('landings must be odd')
    d=list(durations)
    if not d:
        raise ValueError('at least one duration is required')
    for value in d:
        _integer(value,'duration',1)
    if max(d)>target or target>=(landings+1)*min(d):
        raise ValueError('tight-fill duration hypotheses fail')
    h=2*target
    extended=h+max(d)
    validate_pieces(potential,extended)
    if potential[0].at(0)>0:
        raise ValueError('initial potential must be nonpositive')
    wait_tests=flight_tests=0
    for index,piece in enumerate(potential):
        if piece.lo<piece.hi:
            wait_tests+=1
            if piece.slope>0:
                raise ValueError('increasing wait potential')
        if index:
            wait_tests+=1
            previous=potential[index-1]
            if piece.at(piece.lo)>previous.at(previous.hi):
                raise ValueError('upward wait discontinuity')
    for duration in d:
        flight_tests+=shifted_le(potential,potential,2*duration,-1-duration,extended)
    numerator=_at(potential,h)+landings*(target+2)
    return Result(numerator,1,numerator,wait_tests,flight_tests,0)


def verify_additive(durations, landings, target, potentials):
    """Independently check the fixed tight-fill price certificate implicitly.

    The model has central duration d_i+d_j, c_i=target+1-d_i, q=1,
    mu(I,i)=mu(i,G)=target+2 and all other prices zero. Thus central flights
    are proved by composing checked i->I and I->j inequalities; their route
    inequalities hold because every central route potential is identical.
    This function does not consume or trust the rounded-clock dynamic program.
    """
    _integer(landings, 'landings', 1)
    _integer(target, 'target', 1)
    if landings % 2 != 1:
        raise ValueError('landings must be odd')
    d = list(durations)
    if not d:
        raise ValueError('at least one duration is required')
    for value in d:
        _integer(value, 'duration', 1)
    if max(d) > target or target >= (landings + 1) * min(d):
        raise ValueError('tight-fill duration hypotheses fail')
    horizon, price = 2*target, target+2
    goal = len(d)+1
    if len(potentials) != goal+1:
        raise ValueError('potential dimensions')
    for pieces in potentials:
        validate_pieces(pieces, horizon)
    if potentials[0][0].at(0) > 0:
        raise ValueError('initial potential must be nonpositive')
    wait_tests = flight_tests = route_tests = 0
    for pieces in potentials:
        for index, piece in enumerate(pieces):
            if piece.lo < piece.hi:
                wait_tests += 1
                if piece.slope > 0:
                    raise ValueError('increasing wait potential')
            if index:
                wait_tests += 1
                previous = pieces[index-1]
                if piece.at(piece.lo) > previous.at(previous.hi):
                    raise ValueError('upward wait discontinuity')
    rho = [0, *([price]*len(d)), 2*price]
    for i, duration in enumerate(d, 1):
        cost = target+1-duration
        for a,b,weight,edge_price in ((0,i,cost-price,price), (i,0,0,0),
                                      (goal,i,cost,0), (i,goal,-price,price)):
            route_tests += 1
            if rho[b] > rho[a]+edge_price:
                raise ValueError('route inequality fails')
            flight_tests += shifted_le(potentials[a],potentials[b],duration,
                                       weight,horizon)
    numerator = potentials[goal][-1].at(horizon)+(landings+1)*price
    return Result(numerator,1,numerator,wait_tests,flight_tests,route_tests)


def _integer_tree(value):
    """Reject bools/floats/custom objects in the fixed numerical metadata."""
    if type(value) is int:
        return True
    if type(value) in (list,tuple):
        return all(_integer_tree(item) for item in value)
    if type(value) is dict:
        return all(_integer_tree(key) and _integer_tree(item)
                   for key,item in value.items())
    return False


def check_generated(certificate, full=False):
    """Check generated data independently, optionally against the full graph.

    Default verification checks the scalar recurrence with O(n*J) tests. full=True materializes and checks every central flight, for small
    cross-checks. Checking cost belongs in every end-to-end comparison.
    """
    if certificate.get('available') is not True:
        raise ValueError('there is no generated certificate to check')
    d = certificate['durations']
    target, landings = certificate['target'],certificate['landings']
    goal, price = len(d)+1,target+2
    expected = dict(costs=[target+1-value for value in d], horizon=2*target,
                    passengers=(landings+1)//2, planes=1, q=1, price=price,
                    threshold=landings*(target+1)-target,
                    rho=[0,*([price]*len(d)),2*price],
                    prices={(a,b):price for i in range(1,goal)
                            for a,b in ((0,i),(i,goal))}, scalar_horizon=2*target+max(d))
    if any(not _integer_tree(certificate[key]) or certificate[key] != value
           for key,value in expected.items()):
        raise ValueError('certificate is not the fixed additive tight-fill family')
    scalar_result=verify_scalar(d,landings,target,certificate['scalar_potential'])
    if full:
        from factoring_price_certificate import verify
        central = [[a+b for b in d] for a in d]
        result = verify(d,d,certificate['costs'],central,
                        certificate['passengers'],certificate['planes'],
                        certificate['horizon'],certificate['q'],
                        certificate['prices'],lift_scalar(certificate),
                        certificate['rho'])
    else:
        result = scalar_result
    if result.numerator != scalar_result.numerator:
        raise ValueError('scalar and complete-network results differ')
    if (type(certificate['proposed_bound']) is not int
            or result.cost_bound != certificate['proposed_bound']):
        raise ValueError('proposed and independently checked bounds differ')
    if (type(certificate['proposed_exclusion']) is not bool or
            certificate['proposed_exclusion'] != result.excludes(certificate['threshold'])):
        raise ValueError('proposed and independently checked exclusion flags differ')
    return result


def public_summary(certificate, checked=None):
    """JSON-friendly measured metadata; does not serialize the certificate."""
    if not certificate.get('available'):
        return certificate.copy()
    summary = {key: certificate[key] for key in
               ('available','representation','landings','target','horizon','threshold','proposed_bound',
                'proposed_exclusion','generation')}
    if checked is not None:
        summary['proposed_exclusion'] = checked.excludes(certificate['threshold'])
        summary['checked'] = asdict(checked)
        summary['strict_gap'] = checked.cost_bound - certificate['threshold']
    return summary
