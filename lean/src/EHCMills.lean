import ESeriesHeatFlank
import EHCEngine

/-! A continued fraction for the Gaussian Mills ratio. The successive
ratios are nonnegative moments, so any finite truncation is enclosed by
the indicated interval tail. -/
noncomputable section
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open Real MeasureTheory Set Filter Topology AppendixA
def q (x : ℝ) (j : ℕ) (t : ℝ) := t^j * phi (t+x)
def Q (x : ℝ) (j : ℕ) := ∫ t in Ioi (0:ℝ), q x j t
def ratio (x : ℝ) (j : ℕ) := Q x (j+1)/Q x j
variable {x : ℝ}

theorem q_pos {t : ℝ} (ht : t ∈ Ioi (0:ℝ)) (x : ℝ) (j : ℕ) : 0 < q x j t :=
  mul_pos (pow_pos (show 0 < t from ht) _) (phi_pos _)

theorem q_bound (hx : 1 ≤ x) (j : ℕ) {t : ℝ} (ht : t ∈ Ioi (0:ℝ)) :
    ‖q x j t‖ ≤ Free.basis j t := by
  have hp : 0 < t := ht
  rw [Real.norm_eq_abs,abs_of_pos (q_pos ht _ _),q,Free.basis]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
  unfold phi
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (by positivity)

theorem q_int (hx : 1 ≤ x) (j : ℕ) : IntegrableOn (q x j) (Ioi (0:ℝ)) := by
  refine Integrable.mono' (Free.integ j).integrableOn
    (show Continuous (q x j) by unfold q phi;fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  exact q_bound hx j ht

theorem q_limit (hx : 1 ≤ x) (j : ℕ) : Tendsto (q x j) atTop (𝓝 0) :=
  squeeze_zero_norm' (eventually_gt_atTop (0:ℝ) |>.mono fun _ ht => q_bound hx j ht)
    ((Free.vanish j).mono_left atTop_le_cocompact)

theorem Q_pos (hx : 1 ≤ x) (j : ℕ) : 0 < Q x j := by
  have hf : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] q x j := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (q_pos ht x j).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hf (q_int hx j)).mpr
  have he : Function.support (q x j) ∩ Ioi (0:ℝ) = Ioi 0 :=
    inter_eq_self_of_subset_right fun _ h => (q_pos h _ _).ne'
  rw [he,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem Q_first (hx : 1 ≤ x) : Q x 1+x*Q x 0=phi x := by
  have hd (t : ℝ) (_ : t ∈ Ici (0:ℝ)) : HasDerivAt (q x 0)
      (-(q x 1 t+x*q x 0 t)) t := by
    have h := (Free.dphi (t+x)).comp t ((hasDerivAt_id' t).add_const x)
    rw [show q x 0 = fun y => phi (y+x) by funext y; simp [q]]
    simpa only [q,pow_zero,pow_one,one_mul,mul_one,Function.comp_def,neg_mul,add_mul] using h
  have hj := q_int hx 1
  have hk := (q_int hx 0).const_mul x
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hj.add hk).neg (q_limit hx 0)
  rw [integral_neg,integral_add hj hk,integral_const_mul,
    show q x 0 0=phi x by simp [q]] at h
  unfold Q
  linarith only [h]

theorem Q_step (hx : 1 ≤ x) (j : ℕ) :
    Q x (j+2)+x*Q x (j+1)=((j:ℝ)+1)*Q x j := by
  have hd (t : ℝ) (_ : t ∈ Ici (0:ℝ)) : HasDerivAt (q x (j+1))
      (((j:ℝ)+1)*q x j t-(q x (j+2) t+x*q x (j+1) t)) t := by
    have h := (Free.dphi (t+x)).comp t ((hasDerivAt_id' t).add_const x)
    refine (((hasDerivAt_id' t).pow (j+1)).mul h).congr_deriv ?_
    simp [q,pow_succ]
    ring
  have hj := q_int hx (j+2)
  have hk := (q_int hx (j+1)).const_mul x
  have hl := (q_int hx j).const_mul ((j:ℝ)+1)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (hl.sub (hj.add hk)) (q_limit hx (j+1))
  have ht : IntegrableOn (fun t => q x (j+2) t+x*q x (j+1) t) (Ioi (0:ℝ)) := hj.add hk
  rw [integral_sub hl ht,integral_add hj hk,integral_const_mul,integral_const_mul,
    show q x (j+1) 0=0 by simp [q]] at h
  unfold Q
  linarith only [h]

theorem ratio_pos (hx : 1 ≤ x) (j : ℕ) : 0 < ratio x j :=
  div_pos (Q_pos hx _) (Q_pos hx _)

theorem ratio_eq (hx : 1 ≤ x) (j : ℕ) :
    ratio x j = ((j:ℝ)+1)*(1/(x+ratio x (j+1))) := by
  have hp : 0 < x := by linarith
  have h₁ := Q_pos hx j
  have h₂ := Q_pos hx (j+1)
  have h₃ := Q_pos hx (j+2)
  unfold ratio
  field_simp
  linarith only [Q_step hx j]

#print axioms ratio_eq
end AppendixE.Series.Numeric
