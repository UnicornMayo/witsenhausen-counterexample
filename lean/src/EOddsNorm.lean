import EOddsMoments

/-! The quadratic term in the second derivative is controlled by an
L² estimate using the first two absolute moments at full slope. -/
noncomputable section
namespace AppendixE.Odds.Arc.Local
open Real MeasureTheory Set AppendixD End.Ref Intv
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

variable {a : Local} {p : Params} {x y : ℝ}

theorem Regular.norm (h : a.Regular) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {j : ℝ → ℝ} (hj : Continuous j)
    (ht : ∀ᵐ x ∂a.law, |j x| ≤ A*|a.t x|+B) :
    (∫ x, j x^2 ∂a.law) ≤ (0.1*A+B)^2 := by
  let _ := h.prob
  have hu : (∫ x, j x^2 ∂a.law) ≤
      ∫ x, A^2*a.t x^2+(2*A*B)*|a.t x|+B^2 ∂a.law := by
    apply integral_mono_ae (h.int (hj.pow 2)) (h.int (by have := a.t_cont;fun_prop))
    filter_upwards [ht] with x hx
    have hy := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hy
    exact hy.trans_eq (by rw [add_sq,mul_pow,sq_abs];ring)
  have hf : Integrable (fun x => A^2*a.t x^2+(2*A*B)*|a.t x|) a.law :=
    ((h.mom_int 2).const_mul _).add ((h.int a.t_cont).abs.const_mul _)
  rw [integral_add hf (integrable_const _),
    integral_add ((h.mom_int 2).const_mul _) ((h.int a.t_cont).abs.const_mul _),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at hu
  have h₂ := h.second
  unfold moment at h₂
  linarith only [hu,mul_le_mul_of_nonneg_left h.abs_t (show 0 ≤ A*B by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg A)]

theorem Regular.pulse_bound (h : a.Regular) (hs : Shape a p) (hi : Inputs a p)
    (hx : x ∈ Icc a.p a.q) :
    |2*a.e*v a.z x+3*a.g*((v a.z x)^2-u a.z)| ≤
      val p.P.abs.hi*|a.t x|+3*0.00591*val p.J.abs.hi := by
  have hv : Hit p.I (v a.z x) := by
    rw [←a.coeff_v]
    exact (hs.state hx).damp hs.inner₀ ⟨h.omega.1.le,h.omega.2⟩
  have hp : Hit p.P (2*a.e+3*a.g*v a.z x) :=
    (Intv.twice.mul hi.first).add ((thrice.mul hi.second).mul hv)
  have ht : |v a.z x| ≤ |a.t x| := by
    rw [←a.coeff_v,Terms.v,abs_mul,show a.coeff.ω=a.ω by rfl,abs_of_pos h.omega.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h.omega.2
  have hu : u a.z ≤ 0.00591 :=
    (scaled_u h.site).trans (mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ h.omega.1.le h.omega.2))
  rw [show 2*a.e*v a.z x+3*a.g*((v a.z x)^2-u a.z) =
    (2*a.e+3*a.g*v a.z x)*v a.z x-3*u a.z*a.g by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) h.u_nonneg : 0 ≤ 3*u a.z)]
  exact add_le_add (mul_le_mul hp.abs.2 ht (abs_nonneg _) ((abs_nonneg _).trans hp.abs.2))
    (mul_le_mul (by linarith only [hu]) hi.second.abs.2 (abs_nonneg _) (by norm_num))

theorem Regular.V (h : a.Regular) (hs : Shape a p) (hi : Inputs a p) :
    Hit p.V a.coeff.V := by
  have h₀ := hs.inner₀
  have hp := ((Intv.twice.mul hi.first).add ((thrice.mul hi.second).mul h₀)).abs
  have hg := hi.second.abs
  have h₁ := (abs_nonneg _).trans hp.2
  have h₂ := (abs_nonneg _).trans hg.2
  have hr : Hit p.P.abs (val p.P.abs.hi) := ⟨hp.1.trans hp.2,le_rfl⟩
  have ht : Hit p.J.abs (val p.J.abs.hi) := ⟨hg.1.trans hg.2,le_rfl⟩
  have hx := ((show Hit (R.c 100000) 0.1 by odds_constant).mul hr).add
    ((thrice.mul (show Hit Intv.U 0.00591 by odds_constant)).mul ht)
  have hv := h.norm h₁ (show 0 ≤ 3*0.00591*val p.J.abs.hi by positivity)
    (j:=fun x => 2*a.e*v a.z x+3*a.g*((v a.z x)^2-u a.z))
    (by have := v_cont a.z;fun_prop)
    ((Bayes.group_mem a.p a.q).mono fun _ hx => h.pulse_bound hs hi hx)
  have hh := (show Hit (R.c 625000) 0.625 by odds_constant).mul hi.K
  have hy := h.kappa
  have hz := h.scale
  have hl := hh.mul hx.zeroSq
  rw [mul_zero] at hl
  change Hit _ (∫ x, a.V₀ x ∂a.law)
  unfold V₀
  rw [integral_const_mul]
  exact ⟨hl.1.trans (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)),
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 0.625*(a.K/a.σ))).trans (hh.mul hx.sq).2⟩

theorem Regular.fits (h : a.Regular) (hs : Shape a p) (hi : Inputs a p) : Fits p a.coeff := by
  have hx := (nominal_bounds h.site).2
  have hy := (nominal_bounds (by rw [abs_neg];exact h.site : |-a.z| ≤ 26)).2
  refine ⟨⟨h.omega.1.le,h.omega.2⟩,hs.lo,hs.hi,hs.lo₀,hs.hi₀,hs.g₀,h.base,
    ⟨?_,hi.caps.2.2⟩,hi.gamma,?_,?_,h.x hi,h.y hi,h.w hi,hi.first,hi.second,
    hi.third,hi.fourth,hi.rate,h.m₁,h.m₂,h.m₃ hs,h.m₄ hs,h.q₂ hs,h.V hs hi⟩
  · exact (show val p.B.lo ≤ 0 from by norm_num [Params.B,val]).trans hi.caps.2.1
  · norm_num [Hit,nom,R.bin,val,Intv.D,coeff]; constructor <;> linarith only [hx.1,hx.2]
  norm_num [Hit,nom,R.bin,val,Intv.D,coeff]; constructor <;> linarith only [hy.1,hy.2]

#print axioms Regular.fits
end AppendixE.Odds.Arc.Local
