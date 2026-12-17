import ESeriesHeatLaplace

/-! Exact recurrence of the two one-sided exponential convolutions. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

def flank (D L s : ℝ) (n : ℕ) (t : ℝ) := exp (-t/2)*ψ n ((s*t+L)/D)
def V (D L s : ℝ) (n : ℕ) := ∫ t in Ioi (0:ℝ), flank D L s n t
variable {D L s : ℝ} {n : ℕ}

theorem flank_bound (D L s : ℝ) (n : ℕ) (t : ℝ) :
    ‖flank D L s n t‖ ≤ exp (-t/2)*(phi 0*μ n) := by
  rw [flank,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (psi_bound _ _) (exp_pos _).le

theorem flank_int (D L s : ℝ) (n : ℕ) : IntegrableOn (flank D L s n) (Ioi (0:ℝ)) := by
  have hi := lap_int (by norm_num : (0:ℝ)<1/2)
  have hc : Continuous (flank D L s n) := by
    have hh := psi_cont n
    unfold flank
    fun_prop
  apply Integrable.mono' (hi.mul_const (phi 0*μ n)).integrableOn hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change _ ≤ lap (1/2) t * _
  rw [lap,abs_of_pos (show 0 < t from ht),show -(1/2*t)= -t/2 by ring]
  exact flank_bound _ _ _ _ _

theorem flank_limit (D L s : ℝ) (n : ℕ) : Tendsto (flank D L s n) atTop (𝓝 0) := by
  have hv : Tendsto (fun t : ℝ => exp (-t/2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0:ℝ)<2))
  exact squeeze_zero_norm' (.of_forall (flank_bound D L s n))
    (by simpa using hv.mul_const (phi 0*μ n))

theorem flank_step (hD : 0 < D) (hs : s^2=1) (L : ℝ) (n : ℕ) :
    V D L s (n+1) = s*D*(ψ n (L/D)-V D L s n/2) := by
  have hd (t : ℝ) (_ : t ∈ Ici (0:ℝ)) : HasDerivAt (flank D L s n)
      ((-1/2)*flank D L s n t+(-s/D)*flank D L s (n+1) t) t := by
    have h := hasDerivAt_id' t
    have h₁ := (dpsi n _).comp t (((h.const_mul s).add_const L).div_const D)
    refine (((h.neg.div_const 2).exp).mul h₁).congr_deriv ?_
    simp only [flank,Pi.neg_apply,Function.comp_apply]
    ring
  have h₁ := (flank_int D L s n).const_mul (-1/2)
  have h₂ := (flank_int D L s (n+1)).const_mul (-s/D)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (h₁.add h₂) (flank_limit _ _ _ _)
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    show flank D L s n 0=ψ n (L/D) by simp [flank]] at h
  unfold V
  have hw := congrArg (fun x => s*D*x) h
  have ht : s*D*(-s/D)= -1 := by field_simp;linarith only [hs]
  rw [mul_add,←mul_assoc _ (-s/D),ht] at hw
  linarith only [hw]

theorem scaled_tail (hD : 0 < D) (x : ℝ) (f : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), f (t/D+x)) = D*(∫ y in Ioi x, f y) := by
  let g := fun t : ℝ => t/D+x
  have hm : MonotoneOn g (Ioi 0) :=
    fun _ _ _ _ ht => add_le_add_left (div_le_div_of_nonneg_right ht hD.le) _
  have hd (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : HasDerivWithinAt g (1/D) (Ioi 0) t :=
    (((hasDerivAt_id' t).div_const D).add_const x).hasDerivWithinAt
  have hs : g '' Ioi 0 = Ioi x := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact lt_add_of_pos_left _ (div_pos (show 0 < t from ht) hD)
    intro hy
    exact ⟨(y-x)*D,mul_pos (sub_pos.mpr hy) hD,by unfold g;field_simp;ring⟩
  have hw := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm f
  simp only [hs,smul_eq_mul,integral_const_mul,g] at hw
  rw [hw];field_simp

theorem flank_zero (hD : 0 < D) (hs : s^2=1) (L : ℝ) :
    V D L s 0 = D*exp (D^2/8+s*L/2)*(∫ y in Ioi (D/2+s*(L/D)), phi y) := by
  have hh : flank D L s 0 =
      fun t => exp (D^2/8+s*L/2)*phi (t/D+(D/2+s*(L/D))) := by
    funext u
    unfold flank ψ phi
    rw [H,mul_one,←mul_div_assoc,←mul_div_assoc,←exp_add,←exp_add]
    congr 2
    field_simp
    ring_nf
    simp only [hs]
    ring
  rw [V,hh,integral_const_mul,scaled_tail hD]
  ring

#print axioms flank_step
#print axioms flank_zero
end AppendixE.Series.Thermal
