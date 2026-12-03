# Water-filling characterization, monotonicity, and closed active-set formula

3 December 2026 UTC. Direct mathematical consequences of the audited full
all-profile claim (not separately Lean verified, no publication). Let q be a
finite normalized, nonnegative vector and let x(q)>0 be the unique root of
the capacity equation, R(q)=ln(1+x(q)), natural-log units.

For any fixed x>0, let lambda_x>0 be the unique solution of
    lambda_x = x sum_i (q_i-lambda_x)_+ .
Existence/uniqueness follows from the continuous strictly increasing
left-minus-right function, negative at zero and positive at max q.
Define w*_i=(q_i/lambda_x-1)_+. Then sum_i w*_i=1/x. The finite
variational formula is
    F_x(q) = max_{w_i>=0, sum w_i<=1/x} sum_i q_i ln(1+w_i)
           = sum_i q_i ln(1+w*_i).
Indeed log's tangent upper bound at 1+w*_i has derivative
q_i/(1+w*_i)=min(q_i,lambda_x). For a feasible w,
    sum_i q_i(ln(1+w_i)-ln(1+w*_i))
    <= sum_i min(q_i,lambda_x)(w_i-w*_i)
    <= lambda_x sum_i (w_i-w*_i) <= 0.
On active positive w*_i derivative=lambda_x; on others w*_i=0 and
the derivative<=lambda_x multiplies the nonnegative w_i. This proves
the maximum exactly, including zero q_i without an undefined logarithm.

Thus the rate is characterized by the unique equation
    ln(1+x) = F_x(q).
For fixed x, F_x is a symmetric convex function of q (a maximum of
linear functions over a permutation-invariant compact feasible set).
It is consequently Schur-convex: if q majorizes q', pad zeros to a common
length, then q'=D q for a doubly stochastic matrix D, or equivalently
a convex combination of permutations of q. Convexity and symmetry give
F_x(q')<=F_x(q). For fixed q, F_x decreases with x because its feasible
set shrinks. Since ln(1+x) is strictly increasing, comparing the two
root equations yields x(q')<=x(q). Therefore the exact PPT-preserving-
assisted capacity is Schur-convex in the probability profile. No strict
monotonicity claimed for redistributions among inactive labels.
In particular uniform on m entries minimizes the capacity (at least
ln(1+1/sqrt(m))) and a pure profile maximizes it (ln2).

For a given active set A={i:q_i>lambda_x}, put k=|A|>=1, P=sum_A q_i.
Then lambda_x=xP/(1+kx), and
    F_x(q)=P[ln(k+1/x)-H(q_A/P)]
where H is Shannon entropy in nats of the normalized active vector.
Consequently every active-set regime reduces to a one-variable
elementary equation using only the active mass and entropy. Verify
the chosen k against lambda_x lying between the k-th and (k+1)-st
largest q_i. If all m positive labels are active, P=1 and H=H(q);
the equation is quadratic in x:
    e^H x^2+(e^H-m)x-1=0,
so
    x=(m-e^H+sqrt((m-e^H)^2+4e^H))/(2e^H).
This formula is valid only on the all-active regime, explicitly
lambda_x=x/(1+mx)<min q_i. Equal-to-threshold labels may instead be
assigned inactive; they contribute zero and the two formulas agree.

This exhibits a nontrivial dependence on the entire profile,
not only the largest probability. It complements the strict gap
from the prior exact transpose norm for nonuniform support profiles.
It does not solve the original unassisted channel capacity or an
optimal zero-error rate, and is not a separate result count.
