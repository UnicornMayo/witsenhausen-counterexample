import ARisk

/-! The largest reduction of a quadratic cost relative to the zero estimator.
An increasing sequence of pointwise reductions is attained by bounded choices. -/
noncomputable section
namespace MainPaper.Gaussian
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1200000

def gain (a b : ℝ) : ℝ≥0∞ :=
  if a < 0 then ⊤ else ENNReal.ofReal (b^2) / ENNReal.ofReal a

namespace Trial

def reduction (a b g : ℝ) := 2*b*g-a*g^2

/-- For positive curvature use the optimum as soon as it lies in the box.
Else choose the endpoint with the larger reduction. -/
def pick (a b : ℝ) (n : ℕ) : ℝ :=
  if 0 < a then (if |b/a| ≤ n then b/a else 0) else
    if 0 ≤ b then n else -(n:ℝ)

theorem reduction_le (a b g : ℝ) : ENNReal.ofReal (reduction a b g) ≤ gain a b := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · rw [gain,ite_eq_left ha]; exact le_top
  · by_cases hb : b = 0
    · simp [hb,reduction]
    have he : ENNReal.ofReal (b^2) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_ne_zero hb)
    rw [gain,ite_eq_right (lt_irrefl _),ENNReal.ofReal_zero,ENNReal.div_zero he]
    exact le_top
  · rw [gain,ite_eq_right ha.not_gt,← ENNReal.ofReal_div_of_pos ha]
    apply ENNReal.ofReal_le_ofReal
    rw [reduction,le_div_iff₀ ha]
    linarith only [sq_nonneg (b-a*g)]

theorem estimate {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) (n : ℕ) :
    AppendixA.Estimator (fun y => pick (a y) (b y) n) := by
  constructor
  · exact Measurable.ite (measurableSet_lt measurable_const ha)
      (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (hb.div ha)) measurable_const)
        (hb.div ha) measurable_const)
      (Measurable.ite (measurableSet_le measurable_const hb)
        measurable_const measurable_const)
  refine ⟨n,by positivity,fun x => ?_⟩
  apply le_trans (b := (n:ℝ)) _ (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (abs_nonneg x)))
  unfold pick
  split_ifs <;> first | assumption | simp

lemma formula (a b : ℝ) (n : ℕ) :
    reduction a b (pick a b n) =
      if 0 < a then (if |b/a| ≤ n then b^2/a else 0)
      else 2*|b| *n-a*(n:ℝ)^2 := by
  unfold pick reduction
  by_cases ha : 0 < a
  · rw [ite_eq_left ha,ite_eq_left ha]
    split_ifs
    · field_simp; ring
    ring
  rw [ite_eq_right ha,ite_eq_right ha]
  rcases le_or_gt 0 b with h|h
  · rw [ite_eq_left h,abs_of_nonneg h]
  rw [ite_eq_right h.not_ge,abs_of_neg h]
  ring

lemma pos (a b : ℝ) (n : ℕ) : 0 ≤ reduction a b (pick a b n) := by
  rw [formula]
  rcases lt_or_ge 0 a with h|h
  · rw [ite_eq_left h]
    split <;> positivity
  rw [ite_eq_right h.not_gt]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans (by positivity))

lemma mono (a b : ℝ) : Monotone (fun n => reduction a b (pick a b n)) := by
  intro m n h
  dsimp only
  have hmn : (m:ℝ) ≤ n := Nat.cast_le.mpr h
  by_cases ha : 0 < a
  · by_cases hm : |b/a| ≤ m
    · rw [formula,formula,ite_eq_left ha,ite_eq_left ha,ite_eq_left hm,ite_eq_left (hm.trans hmn)]
    rw [formula a b m,ite_eq_left ha,ite_eq_right hm]
    exact pos a b n
  rw [formula,formula,ite_eq_right ha,ite_eq_right ha]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hmn (by positivity))
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by positivity) hmn 2) (le_of_not_gt ha))

lemma unbounded {a b : ℝ} (he : a < 0 ∨ (a = 0 ∧ b ≠ 0)) (x : ℝ) :
    ∃ n, x ≤ reduction a b (pick a b n) := by
  rcases he with ha|⟨rfl,hb⟩
  · obtain ⟨n,hn⟩ := exists_nat_ge (max 1 (x/(-a)))
    obtain ⟨hl,hr⟩ := max_le_iff.mp hn
    refine ⟨n,?_⟩
    rw [formula,ite_eq_right ha.not_gt]
    have h1 := (div_le_iff₀ (neg_pos.mpr ha)).mp hr
    have h2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    linarith only [h1,mul_le_mul_of_nonpos_left h2 ha.le,
      show 0 ≤ 2*|b| *(n:ℝ) by positivity]
  have hp : 0 < 2*|b| := mul_pos (by norm_num) (abs_pos.mpr hb)
  obtain ⟨n,hn⟩ := exists_nat_ge (x/(2*|b|))
  refine ⟨n,?_⟩
  rw [formula,ite_eq_right (lt_irrefl _),zero_mul,sub_zero,mul_comm]
  exact (div_le_iff₀ hp).mp hn

theorem iSup_eq (a b : ℝ) :
    (⨆ n : ℕ, ENNReal.ofReal (reduction a b (pick a b n))) = gain a b := by
  refine le_antisymm (iSup_le fun _ => reduction_le _ _ _) ?_
  by_cases h : 0 < a
  · obtain ⟨n,hn⟩ := exists_nat_ge |b/a|
    refine le_trans ?_ (le_iSup _ n)
    rw [gain,ite_eq_right h.not_gt,← ENNReal.ofReal_div_of_pos h,
      formula,ite_eq_left h,ite_eq_left hn]
  by_cases he : a = 0 ∧ b = 0
  · simp [gain,he.1,he.2]
  have h' : a < 0 ∨ (a = 0 ∧ b ≠ 0) := by
    rcases (le_of_not_gt h).lt_or_eq with ha|ha
    · exact .inl ha
    exact .inr ⟨ha,fun hb => he ⟨ha,hb⟩⟩
  apply le_trans (le_top (a:=gain a b))
  apply eq_top_iff.mp
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨n,hn⟩ := unbounded h' r
  refine le_trans ?_ (le_iSup _ n)
  simpa using ENNReal.ofReal_le_ofReal hn

end Trial
end MainPaper.Gaussian
