# One-piece affine prices cannot exceed the tight-fill interval test

Status: informal proof, independently derived for the current research review.
No claim of Lean formalization or literature novelty.

## Statement

Use the tight-fill MZT family: an odd positive integer s=2t-1, one plane,
positive durations d_i<=T, H=2T, K=T+1, landing costs c_i=K-d_i,
symmetric hub durations d_i, and central durations d_i+d_j. The query cost is
C=sK-T. The usual tight-fill hypothesis T<(s+1)min_i d_i may be imposed,
but the following obstruction does not need it.

Suppose the ordinary exact-s cardinality interval test passes:

    s*min_i d_i <= T <= s*max_i d_i.

Let q>=0, let every flight price mu(e)>=0, and let rho satisfy the passenger
route inequalities with rho(I)<=0. Suppose valid walk potentials have just one
affine piece over the entire horizon, with possibly different slopes:

    V_x(tau)=a_x*tau+b_x,  0<=tau<=H,  V_I(0)=b_I<=0.

Then the price numerator D=V_G(H)+t*rho(G) satisfies the stronger inequality

    D <= q*C + b_I - (t-1)*H*abs(a_I-a_G) <= q*C.

For q>0, such a certificate cannot prove cost greater than C. For q=0 it
cannot prove time infeasibility by a positive numerator. This holds even if
all central-city slopes differ. At least one location must need a breakpoint
if a finite piecewise-affine price certificate is to exclude an instance
that passes the interval test.

## Proof

Put alpha=a_I, gamma=a_G, and Delta=b_G-b_I. For a fixed city i, define the
weights of the two hub trips (each comprising two individual flights):

    F_i=q*c_i-mu(I,i)-mu(i,G),
    R_i=q*c_i-mu(G,i)-mu(i,I).

Because 2*d_i<=H, each whole trip can be placed either at time zero or so that
it ends at H. Summing its two valid flight inequalities cancels the central
potential exactly. The affine form of the two hub potentials gives

    F_i >= Delta + 2*d_i*gamma,                         (forward at zero)
    F_i >= Delta + H*(gamma-alpha) + 2*d_i*alpha,       (forward ending H)
    R_i >= -Delta + 2*d_i*alpha,                       (reverse at zero)
    R_i >= -Delta + H*(alpha-gamma) + 2*d_i*gamma.      (reverse ending H)

The passenger route I->i->G has

    rho(G)<=rho(I)+mu(I,i)+mu(i,G)<=mu(I,i)+mu(i,G).

Together with nonnegativity of reverse-trip prices, this implies

    t*F_i+(t-1)*R_i+t*rho(G) <= q*s*c_i.                (1)

If alpha>=gamma, use the first and fourth trip bounds. Since t+(t-1)=s,

    t*F_i+(t-1)*R_i
      >= Delta+2*s*d_i*gamma+(t-1)*H*(alpha-gamma).     (2)

If gamma>=alpha, use the second and third trip bounds:

    t*F_i+(t-1)*R_i
      >= Delta+2*s*d_i*alpha+t*H*(gamma-alpha).         (3)

The interval hypothesis supplies nonnegative weights lambda_i, summing to
one, supported on at most a shortest and a longest city, such that

    sum_i lambda_i*d_i=T/s.

If all durations coincide, the interval hypothesis already gives that same
identity and one city suffices. Average (1) and the applicable lower bound
(2) or (3) with these lambda_i. The right side becomes

    q*s*(K-sum_i lambda_i*d_i)=q*(sK-T)=q*C.

In the alpha>=gamma case the averaged lower bound plus t*rho(G) is

    Delta+H*gamma+(t-1)*H*(alpha-gamma)+t*rho(G).

In the gamma>=alpha case it is

    Delta+H*alpha+t*H*(gamma-alpha)+t*rho(G)
      =Delta+H*gamma+(t-1)*H*(gamma-alpha)+t*rho(G).

Thus both cases yield

    q*C >= D-b_I+(t-1)*H*abs(alpha-gamma),

which is the assertion. QED.

## Scope and interpretation

The proof does not construct an executable s-trip walk within H. It combines
inequalities for individually executable two-flight trips, which is legitimate
for an affine potential even when their abstract concatenation exceeds H.
It therefore demonstrates a limitation of one-piece certificates, not a new
fractional feasible solution for the full time-dependent price relaxation.

Waiting inequalities force nonpositive affine slopes, but their signs were
not needed in this argument. Central-to-central flight inequalities only add
constraints, so checking them cannot evade the upper bound.

The result does not cover potentials with two or more pieces, modular
potentials, other encodings, or stronger certificate formats. It rules out
spending an LP search budget on globally affine potentials for this family
once the elementary interval test has passed.
