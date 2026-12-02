# Exact scalar comparisons used in the Blanco proof

This note supplements PROOF_ROOT_DRAFT.md with the precise checked scalar
inequalities and certificate thresholds. All inequalities below are on the
averaged-color, sum-over-prefixes scale. The source unnormalized Laplacians are
q_m times these operators, with q_m=1 for m=2 and q_m=2 otherwise; the
source normalized Laplacians are these operators divided by n. The common
positive scale does not change any gap comparison. No approximate eigenvalue is a premise.
Write B_n(c)=D-cH, D=diag(1,...,n), H_ij=1 iff i+j>=n+1 (indices 1-based),
and b_n(c)=its least eigenvalue. Put b_n=b_n(-1).

## Natural blocks

The normalized matrix D^(-1/2) H D^(-1/2) has eigenvalues
(-1)^k/(k+1), 0<=k<n. Indeed D^(-1)H preserves the polynomial evaluation
flag on the n points 1,...,n; on polynomial degree k its leading coefficient
is multiplied by (-1)^k/(k+1) (finite tail sum over i points).
The Vandermonde evaluation flag is a basis, and the symmetric similar
matrix has spectrum in [-1/2,1]. In particular D+H >= D/2.
The strict rational principal-block trial yields b_n<1-1/n for n>=3.
The checked natural comparison is n b_(n-1) >= (n-1)b_n; also b_n>=3/4 for
n>=5. The ordinary unsigned matrix D-H contains the universal-star form;
on the mean-zero subspace its form is at least the squared norm.

An exact harmonic dual certificate is useful repeatedly. For l>=1,
H_l=sum_(j=1)^l 1/j, define y_i=(l/i+H_(l-i)-H_(i-1))/(l+1).
Direct summation gives (D_l+H_l^matrix)y=1 and
S_l=sum_i y_i=l H_l/(l+1). Set S_0=0. Consequently for any real x,z,
E_-(x)+2z sum x >= -S_l z^2 by completing the square (PSD follows from
the normalized spectrum). Keeping first and last coordinates separate
in size n and using this identity on its n-2 middle coordinates gives
b_n>=1-1/(n-S_(n-2)). All statements, including complex forms split
into real and imaginary parts, least eigenvalue attainment, and the
dimension/mean-zero shift surjectivity used in induction, are proved
in Natural* modules.

## Pair form and stars

For unordered positions 0<=a<b<n write d=b-a. The positive opposite-pair
form is
 E_c(v)=(1-c)sum_(a,b)d v_(a,b)^2
       +(1/2)sum_(p,k) w(p,k)(v_p-v_(R_k p))^2.
Here w=c for the d prefix lengths crossing the pair and 1 otherwise.
The directed reversal is an involution with equal weights at both ends,
so a retained undirected edge contributes its full weighted square.
The length-one loop in the modulus-three negative crossing sector gives
the additional bonus sum_(b>0) v_(0,b)^2.

For a lower bound 1-e, let t_d=(1-c)d-1+e. Retain the unit stars of every
fixed-gap fibre centered at (0,d), and the crossing edge of weight c
from (d-1,d) to (0,d) for d>=2. With bonus B, complete squares from outer
leaves inward. The eliminated crossing denominator and residual are
 D_d=t_d+B+c+(n-d-1)t_d/(1+t_d), q_d=c^2/D_d,
 R=e-c+B+sum_(d=2)^(n-1) (e-q_d)/(1+e-q_d).
All eliminated denominators are positive. For m=3 take (c,B,e)=(1/2,1,1/(4n)).
For m=5 take (31/100,0,13/(20n)); crossing weights smaller than 31/100
are handled through positive norm aggregation and the monotonic
Perron comparison. Exact rational checks cover 2<=n<128. For n>=128,
H_n/n<=1/16 (verified at 128 and propagated by increments).
In the first case q_2<=1/6 and sum q_d<=1/6+3/8+1/16 using
q_d<=(n+d)/(4n^2)+1/((n+1)(d-2)) for d>=3. Thus
R>=1/2+127/513-(1/6+3/8+1/16)/(1-1/6)>0.
In the second case let Q=(31/100)^2/(69/100-1/128).
Then q_d<=Q/n*(1+100/(19d))<=1/20 and
sum q_d<=Q*(1+(100/19)/16). Hence
R>=-31/100+127*13/(20*128+13)-Q*(1+(100/19)/16)/(1-1/20)>0.
These give respectively E_(1/2)+bonus>=(1-1/(4n))||v||² and
E_(31/100)>=(1-.65/n)||v||².

For m=6 and n>=7 a two-star retention strengthens the c=1/2 bound.
Set p_d=t_d/(t_d+1+c), w=c/(t_2+1+c). A leaf with the additional
crossing edge to a boundary index r yields after elimination
p_d B_d²+c p_d B_r²+c/(t_d+1+c)(B_d-B_r)².
Retain the last square only at d=2, using (B_2-B_r)^2>=B_2²/2-B_r².
Thus
 D_2=t_2+c+(n-3)(p_2+w/2),
 D_d=t_d+c+(n-d-1)p_d+c sum_(j=2)^(d-1)p_j-w (d>=3).
The residual is e-1/2+sum (e-.25/D_d)/(1+e-.25/D_d).
For n>=96 take e=1/n. H_n/n<=7/128;
D_2>=(n-3)/8; D_d>=(43/64)n(d-2)/(d+1).
Then q_2<=2/93, every q_d<=1/40 and
sum q_d<=2/93+(16/43)(1+21/128). In particular R is at least
-1/2+95/97-(40/39)(2/93+(16/43)(1+21/128))>0.
For 7<=n<96 the residual is certified by exact rational rounding:
positive denominators rounded down and residual contributions down
on the 10^-6 grid. For n<=21 rational natural Rayleigh trials give
a checked upper threshold lambda_n, and e=1-lambda_n; for n>=22
e=1/n. This proves pairEnergy(.5)>=b_n||v||² for all n>=7.

## Modulus five: exact finite and large recurrences

Let u=(sqrt(5)-1)/4, v=(sqrt(5)+1)/4, b^(5)_n=min(b_n(u),b_n(-v)).
The checked positive endpoint lower is b_n(u)>=1-1/(4n) for n>=3:
retain only the first/last off-diagonal term and complete the
first coordinate square; middle-block lower follows from the
normalized spectrum. For c in [.8,.81], the exact harmonic dual
certificate for D+H and the diagonal square completion give
 E_(-c)(x)+2cz sum x>=-c² H_l z²,
since D+cH=c(D+H)+(1-c)D and S_l<=H_l.
Separating first/last coordinates in size j and completing the
first square, set T_j=j-.2-.66 H_(j-2)>0 and e=.66/T_j.
Then c²/e<=T_j and residual
 (j-1)+c+e-c² H_(j-2)-c²/e>=e.
This proves the safe exact lower b_j(-v)>=1-.66/T_j (FiveSafeScalar).

At j=9..29 the selected rational table betaSafeN(j) is the
integer floor of 10^8(1-.66/T_j); it is also below the positive
endpoint lower. Thus it is a common lower endpoint, no matrix
numerical estimate needed. The exact checked integer inequalities
in FiveSafeTable are:
 n betaSafeN(n-1) > (n-1) betaUpperN(n)  (10<=n<=16),
 (n-4) betaSafeN(n-1)+4*74768000 > (n-1) betaUpperN(n)
 (17<=n<=30).
The latter margins exceed 2,674,804 in 10^-8 units. For the
positive pair c=v, integer supersolutions at n=16 and n=19
give lower bounds .74768 and .80557. These integer tables use
crossing weight upper .809017, all other weights 1; coefficient
inequalities imply the quadratic form bounds by the positive
supersolution identity/weighted AM-GM. The pair lower is monotone:
discard the final generator, split states by whether bottom is
marked, and on the marked-bottom block the remaining one-charge
natural positive form dominates the smaller pair lower by the
strict positive endpoint comparison. Thus gamma(n)>=.74768 for
all n>=16, gamma(n)>=.805 for n>=19 (only n>=30 needed).

For n>=31 the checked lower for size n-1 is
 b^(5)_(n-1)>=1-.87/n. Explicitly use H_(n-3)<=n/7,
c in [-.81,.31], normalized spectrum lower E_c>=.59 D,
and complete the middle and first squares. The last residual
denominator is >=n-2.31-1.12 H_(n-3)>=.765n, whereas
c²/e<=.66n/.87 < .759n. The checked upper for size n is
b^(5)_n<1-.65/n. With gamma>=.805 the required recurrence margin is
 (n-4)(1-.87/n)+4*.805-(n-1)(1-.65/n)=2.83/n>0.
This corrects the earlier draft's provisional .9 and margin
.38+2.83/n. The smaller signed exception and selected-word
certificate patterns belong to the exact combinatorial modules.

## Strict endpoint comparison

For 0<c<1, take a strictly positive least eigenvector x of B_n(c),
with lambda=b_n(c)>0 and lambda<1. Put
 T_d=sum_(i=n+1-d)^n x_i,
 W_d=sum_(j=1)^(n-1) min(d,j,n-d,n-j)x_j.
The trial v_(a,b)=x_(b-a) has norm²=sum_(d=1)^(n-1)(n-d)x_d²
and pair energy sum_d x_d*((n-d)d x_d-cW_d).
The eigenvector equation (d-lambda)x_d=cT_d gives
 F_d=W_d-(n-d)T_d, F_0=F_n=0,
 F_(d+1)-2F_d+F_(d-1)=-(1-c)x_d+lambda(x_(n-d+1)-x_(n-d))<0.
The successive mirrored equations establish nonincreasing x on
the initial half: a negative x_j-c*x_(n-j) would propagate to
the center and contradict positivity. The other half uses
lambda<=(1-c)(n+1)/2 from the constant trial. Strict concavity
makes each interior F positive. Thus the pair trial quotient
is strictly below b_n(c), not merely <=.

For the negative endpoint when m>=7, c>=c0=.623 (cos(2pi/7)
satisfies the exact cubic and lies above .623); b_n(-1) is a
common negative-side lower bound via concavity. Let
eps=1/(n-S_(n-2)), lambda=1-eps, N=n-2-c0+eps, t=c0/N.
Take pair trial g_d+t*1_(a=0,d>=2) with
g_1=1 and g_d=c0(1+c0)(n-d-1)/(N(d-lambda)(n-d)).
Its form minus lambda norm² is at most
 A=(n-1)eps-c0-(n-2)c0²/N
   -(c0(1+c0)/N)² sum_(d=2)^(n-2)
      (n-d-1)²/((d-1+eps)(n-d)).
For 3<=n<=63 exact rational A<0. For n>=64, H=H_(n-3)
<=5n/64, S<=H, n eps<=64/59, eps<=c0;
the displayed sum >=(n-3)(H-1-2eps). The exact algebra and
harmonic error bound give
 A<=-11129/10^6 + (((H-1)^2+2)*eps/(n-1)
                    +(H-1)/((n-1)(n-2)^2)).
The two errors are <=27/3717 and 5/(63*3844), with sum<.011129.
So A<0. For n=2 the constant pair trial gives 1-c0<1/2.
All trials nonnegative; larger crossing c only decreases energy.
For m=6,n=2..6 exact rational trials give energy below respectively
27/50,63/100,7/10,3/4,1583/2000 times norm²; exact positive
LDL certificates show B_n(-1) bounded below by those thresholds.
Together with the strict positive endpoint comparison and exact
quotient lift, these prove every strict case of the source conjecture.

## Verification

All named scalar proof modules passed Lean kernel verification, without sorry,
using only propext, Classical.choice, Quot.sound. The finite checks
are kernel reductions of exact integers/rationals, not native_decide.
This is a supporting note, not an independent claim of publication:
the full original all-(m,n) theorem also needs the final finite
selected-word assembly and clean canonical comparator replay.
