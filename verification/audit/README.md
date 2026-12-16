# Optional independent checks

Use the root virtual environment and run these from the package root with assertions enabled. They are supplemental diagnostics and are outside the main proof.

    python3 -B audit/KappaAudit.py
    python3 -B audit/Witness.py
    python3 -B audit/NearAudit.py

## State intervals and weights

KappaAudit.py parameterizes the cells and weights using exact rational state coordinates. The extrema of the normalized weights suffice to check the range of the logarithm of the mass ratio. The code separately sums the split masses covering the uncertain threshold and the first remainder.

## Weakest cases

Witness.py uses the same coefficient routines as Rays.py, then recomputes the integrals using moments relative to the outer mean. It checks the two weakest cells at 49.4368 and 49.4380 against the program output. It is a check of the assembly at two cases. The two full runs provide coverage.

## Independent quadrature for the near estimate

NearAudit.py reads the above source and calls only its near functions. An independent composite 32-node Gauss–Legendre calculation evaluates the three expanded coefficients. On each of 52 subintervals of length .1, the complex disk of radius .1 about the midpoint has \(|y|\le7.1\) and \(|\Im y|\le.1\). The lower likelihood polynomial differs from 1 by less than .016. The other likelihood multiplier differs from 1 by less than .017, and the exponential has argument at most .873, so this summand has positive real part. Thus the denominator has real part greater than .984. Each of the four integrands for the two values and derivatives has modulus below 350. Cauchy's estimate bounds the Taylor tail of degree 63 by \(2(350)2^{-64}\) at half-radius. Positivity and exactness of the quadrature bound the error for each integral by \(4(5.2)(350)2^{-64}\). The combination for any coefficient costs at most four times this bound. Both numerical methods of Rays.py agreed with the independent estimates within \(1.58\cdot10^{-15}\) on all 66 cells. This audit covers the near estimate only.
