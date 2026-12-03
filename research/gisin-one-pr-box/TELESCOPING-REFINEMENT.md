## Elementary simplification of the latitude estimate
For q∈(0,1), s=(1−q²)/(1+q²)>0, t=2q/(1+q²), the already proved Hardy recurrences also imply the exact identity
    s u_i u_{i+1} = t (h_{i+1}−h_i).
Indeed h_{i+1}−h_i=s u_i²/(1+s h_i), while u_{i+1}=t u_i/(1+s h_i).
Consequently Σ_{i=-N}^{N−1}u_i u_{i+1}=(t/s)(h_N−h_{-N})≤2t/s≤2/s.
The finite witness upper bound improves to R≤8/(s m)+4(2m+1)(q²)^N. Choosing m>16/(s L), then N such that 4(2m+1)(q²)^N<L/2, works.
The Lean source uses row numbers r=0,...,2N and assign the even r to Alice, odd r to Bob; exponent r−N means the same symmetric Hardy ladder. Thus there is no need to require N even, but we could if desired. Row mirror 2N−r preserves parity, and both ends are Alice. The last azimuth column and south pole are not separately free inputs. The exact raw finite scenario uses Alice Fin(N+1)×Fin(2m), Bob Option(Fin N×Fin(2m)), with None the north pole.
