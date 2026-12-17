import VerifiedABCDEF

set_option pp.proofs false
set_option pp.explicit false
#print AppendixA.phi
#print AppendixA.risk
#print AppendixA.riskAt
#print AppendixA.err
#print AppendixD.Bayes.lk
#print AppendixD.Bayes.den
#print AppendixD.Bayes.fit
#print AppendixF.Mix.p
#print AppendixF.Mix.q
#print AppendixF.Mix.g
#print AppendixF.Mix.u
#print AppendixF.Mix.gain
#print AppendixF.Mix.signedP
#print AppendixF.Mix.relative
#print AppendixF.Mix.signedU
#print AppendixF.Post.p
#print AppendixF.Post.πw
#print AppendixF.Post.g
#print AppendixF.Post.T
#print AppendixF.Post.Var
#print AppendixF.Post.C
#print AppendixF.Post.diameter
#print AppendixF.Post.cD
#print AppendixF.Spread.atom
#print AppendixF.Spread.cloud
#print AppendixF.Spread.f
#print AppendixF.Spread.moment
#print AppendixF.Spread.segment
#print AppendixF.Spread.term
#print AppendixF.Spread.tail
#print AppendixE.Space.K
#print AppendixE.End.Heat.w
#print AppendixE.Price.atomic
#print AppendixE.Series.μ
#print AppendixE.Series.H
#print AppendixF.Even.G
#print AppendixF.Even.Gk
#print AppendixF.Even.value
#print AppendixF.Even.tail
#print AppendixF.Even.transform
#print AppendixF.Even.bCoeff
#print AppendixF.Even.error
#print AppendixF.Even.m
#print AppendixF.Even.kernel
#print AppendixE.Series.Thermal.P
#print AppendixE.Series.Thermal.U
#print AppendixE.Series.Thermal.W
#print AppendixE.Series.Thermal.Small
#print AppendixE.Series.Thermal.wait
#print AppendixE.Series.Thermal.tail
#print AppendixF.Tail.Rec
#print AppendixF.Tail.Concludes
#print AppendixF.Tail.moments
#print AppendixF.Tail.beta
#print AppendixF.Tail.Both
#print AppendixF.Cheb.Coeff
#print AppendixF.Cheb.size
#print AppendixF.Cheb.eval
#print AppendixF.Cheb.mul
#print AppendixF.Cheb.expansion
#print AppendixF.Cheb.ofGrid

#check AppendixF.Mix.refitting
#print axioms AppendixF.Mix.refitting
#check AppendixF.Mix.estimator
#print axioms AppendixF.Mix.estimator
#check AppendixF.Mix.g_eq
#print axioms AppendixF.Mix.g_eq
#check AppendixF.Mix.log_deriv
#print axioms AppendixF.Mix.log_deriv
#check AppendixF.Mix.injective
#print axioms AppendixF.Mix.injective
#check AppendixF.Mix.relative_deriv
#print axioms AppendixF.Mix.relative_deriv
#check AppendixF.Mix.signed_identity
#print axioms AppendixF.Mix.signed_identity
#check AppendixF.Mix.kernel_iff
#print axioms AppendixF.Mix.kernel_iff
#check AppendixF.Mix.refit
#print axioms AppendixF.Mix.refit
#check AppendixF.Spread.p_atom
#print axioms AppendixF.Spread.p_atom
#check AppendixF.Spread.g_atom
#print axioms AppendixF.Spread.g_atom
#check AppendixF.Post.dg
#print axioms AppendixF.Post.dg
#check AppendixF.Post.var_range
#print axioms AppendixF.Post.var_range
#check AppendixF.Post.dg_le
#print axioms AppendixF.Post.dg_le
#check AppendixF.Post.dT
#print axioms AppendixF.Post.dT
#check AppendixF.Post.polynomial_identity
#print axioms AppendixF.Post.polynomial_identity
#check AppendixF.Post.polynomial_bound_unshifted
#print axioms AppendixF.Post.polynomial_bound_unshifted
#check AppendixF.Post.polynomial_bound
#print axioms AppendixF.Post.polynomial_bound
#check AppendixF.Spread.hermite_orthogonal
#print axioms AppendixF.Spread.hermite_orthogonal
#check AppendixF.Spread.generating
#print axioms AppendixF.Spread.generating
#check AppendixF.Spread.dH
#print axioms AppendixF.Spread.dH
#check AppendixF.Spread.moment_bound
#print axioms AppendixF.Spread.moment_bound
#check AppendixF.Spread.u_lower
#print axioms AppendixF.Spread.u_lower
#check AppendixF.Spread.u_eq
#print axioms AppendixF.Spread.u_eq
#check AppendixF.Spread.expansion
#print axioms AppendixF.Spread.expansion
#check AppendixF.Spread.dexpansion
#print axioms AppendixF.Spread.dexpansion
#check AppendixF.Spread.L2_shifted
#print axioms AppendixF.Spread.L2_shifted
#check AppendixF.Spread.posterior_L2
#print axioms AppendixF.Spread.posterior_L2
#check AppendixF.Spread.limiting_identity
#print axioms AppendixF.Spread.limiting_identity
#check AppendixF.Spread.summable_term
#print axioms AppendixF.Spread.summable_term
#check AppendixF.Spread.refit_bound
#print axioms AppendixF.Spread.refit_bound
#check AppendixF.Spread.score_tail
#print axioms AppendixF.Spread.score_tail
#check AppendixF.Even.value_eq
#print axioms AppendixF.Even.value_eq
#check AppendixF.Even.atomic_eq
#print axioms AppendixF.Even.atomic_eq
#check AppendixF.Even.G_integral
#print axioms AppendixF.Even.G_integral
#check AppendixF.Even.Gk_eq
#print axioms AppendixF.Even.Gk_eq
#check AppendixF.Even.transform_kernel
#print axioms AppendixF.Even.transform_kernel
#check AppendixF.Even.transform_residual
#print axioms AppendixF.Even.transform_residual
#check AppendixF.Even.residual_exact
#print axioms AppendixF.Even.residual_exact
#check AppendixF.Even.residual_even
#print axioms AppendixF.Even.residual_even
#check AppendixF.Even.coefficient
#print axioms AppendixF.Even.coefficient
#check AppendixF.Even.even_moment
#print axioms AppendixF.Even.even_moment
#check AppendixF.Even.gaussian_bound
#print axioms AppendixF.Even.gaussian_bound
#check AppendixF.Even.expansion
#print axioms AppendixF.Even.expansion
#check AppendixF.Even.error_bound
#print axioms AppendixF.Even.error_bound
#check AppendixF.Even.coefficient_exp
#print axioms AppendixF.Even.coefficient_exp
#check AppendixF.Even.kernel_int
#print axioms AppendixF.Even.kernel_int
#check AppendixF.Even.fourier
#print axioms AppendixF.Even.fourier
#check AppendixF.Even.contraction
#print axioms AppendixF.Even.contraction
#check AppendixF.Even.weighted_sum
#print axioms AppendixF.Even.weighted_sum
#check AppendixF.Even.shift
#print axioms AppendixF.Even.shift
#check AppendixF.Even.m_bound
#print axioms AppendixF.Even.m_bound
#check AppendixF.Tail.scalar
#print axioms AppendixF.Tail.scalar
#check AppendixF.Tail.normed
#print axioms AppendixF.Tail.normed
#check AppendixF.Tail.plain
#print axioms AppendixF.Tail.plain
#check AppendixF.Tail.with_moments
#print axioms AppendixF.Tail.with_moments
#check AppendixF.common_tail
#print axioms AppendixF.common_tail
#check AppendixF.scalar_tails
#print axioms AppendixF.scalar_tails
#check AppendixF.Cheb.eval_mul
#print axioms AppendixF.Cheb.eval_mul
#check AppendixF.Cheb.size_mul
#print axioms AppendixF.Cheb.size_mul
#check AppendixF.Cheb.expansion_generating
#print axioms AppendixF.Cheb.expansion_generating
#check AppendixF.Cheb.ofGrid_eval
#print axioms AppendixF.Cheb.ofGrid_eval
#check AppendixF.Cheb.ofGrid_size
#print axioms AppendixF.Cheb.ofGrid_size
#check AppendixF.Cheb.grid_rec
#print axioms AppendixF.Cheb.grid_rec
#check AppendixF.coefficient_tails
#print axioms AppendixF.coefficient_tails
#check AppendixF.Even.translated_enclosure
#print axioms AppendixF.Even.translated_enclosure
#check AppendixF.Even.translation_15_76
#print axioms AppendixF.Even.translation_15_76
