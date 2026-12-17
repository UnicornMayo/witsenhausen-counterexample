import EEndOverlap

/-! A uniform quadratic support for the shifted, Gaussian-weighted
quadratic heat polynomial. The three coefficients are independent
of the tilt, so the support integrates exactly against the even weight. -/
noncomputable section
namespace AppendixE.End.Heat.Support
open Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

def P (a x : ℝ) := a^3-3*a+(a^2-1)*x-a*x^2-x^3
def Q (a x : ℝ) := 0.95*(a^3-3*a)+0.17*a^3*x-0.47*a^3*x^2

theorem map {a l u : ℝ} (hl : l ≤ a) (hu : a < u) :
    ∃ t : ℝ, 0 ≤ t ∧ a = (l+u*t)/(1+t) := by
  let t := (a-l)/(u-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hu).le
  refine ⟨t,ht,(eq_div_iff (by positivity : 1+t ≠ 0)).mpr ?_⟩
  have hs : (u-a)*t = a-l := mul_div_cancel₀ _ (sub_pos.mpr hu).ne'
  linarith only [hs]

theorem lower_one {a x : ℝ} (hl : 3.24 ≤ a) (hu : a < 3.72) (ha : -1.2 ≤ x) (hb : x < 0.7) :
    Q a x ≤ P a x*(1-x^2/2) := by
  obtain ⟨t,ht,rfl⟩ := map hl hu
  unfold P Q
  rcases lt_or_ge x (-0.6) with he|he
  · obtain ⟨s,hs,rfl⟩ := map ha he
    field_simp
    rw [←sub_nonneg]
    ring_nf
    positivity
  rcases lt_or_ge x 0 with h|h
  · obtain ⟨s,hs,rfl⟩ := map he h
    field_simp
    rw [←sub_nonneg]
    ring_nf
    positivity
  obtain ⟨s,hs,rfl⟩ := map h hb
  field_simp
  rw [←sub_nonneg]
  ring_nf
  positivity

theorem lower_two {a x : ℝ} (hl : 3.24 ≤ a) (hu : a < 3.72) (ha : 0.7 ≤ x) (hb : x < 1.6) :
    Q a x ≤ P a x*(0.9-0.3*x^2) := by
  obtain ⟨t,ht,rfl⟩ := map hl hu
  obtain ⟨s,hs,rfl⟩ := map ha hb
  unfold P Q
  field_simp
  rw [←sub_nonneg]
  ring_nf
  positivity

theorem belowP {a x : ℝ} (hl : 3.24 ≤ a) (hu : a < 3.72) (hb : x < 10) :
    Q a x ≤ P a x := by
  obtain ⟨t,ht,rfl⟩ := map hl hu
  unfold P Q
  rcases lt_or_ge x (-1.2) with he|he
  · obtain ⟨s,hs,hh⟩ := exists_nonneg_add_of_le he.le
    rw [show x= -1.2-s by linarith]
    field_simp
    rw [←sub_nonneg]
    ring_nf
    positivity
  rcases lt_or_ge x 0 with h|h
  · rcases lt_or_ge x (-0.5) with hs'|hs'
    · obtain ⟨s,hs,rfl⟩ := map he hs'
      field_simp
      rw [←sub_nonneg]
      ring_nf
      positivity
    obtain ⟨s,hs,rfl⟩ := map hs' h
    field_simp
    rw [←sub_nonneg]
    ring_nf
    positivity
  obtain ⟨s,hs,rfl⟩ := map h hb
  field_simp
  rw [←sub_nonneg]
  ring_nf
  positivity

theorem exp_two (x : ℝ) : 0.9-0.3*x^2 ≤ exp (-x^2/2) := by
  rcases le_total 3 (x^2) with hx|hx
  · linarith only [hx,exp_pos (-x^2/2)]
  have he : 0.60 ≤ exp (-0.5) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  rw [show -x^2/2 = -0.5+(0.5-x^2/2) by ring,exp_add]
  linarith only [mul_le_mul he (add_one_le_exp (0.5-x^2/2)) (by linarith) (exp_pos _).le]

#print axioms lower_one
end AppendixE.End.Heat.Support

namespace AppendixE.End.Heat.Support
open Real
set_option maxHeartbeats 1700000

theorem support {a : ℝ} (hl : 3.24 ≤ a) (hu : a < 3.72) (x : ℝ) :
    Q a x ≤ P a x*exp (-x^2/2) := by
  have ha : 0 < a := by linarith
  have hh : a^3 ≤ 14*a := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu.le 2) ha.le,ha]
  have hp : exp (-x^2/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  rcases lt_or_ge x 10 with hx|hx
  · rcases le_total (P a x) 0 with hs|hs
    · exact (belowP hl hu hx).trans (le_mul_of_le_one_right hs hp)
    have hn : 0 ≤ P a x*exp (-x^2/2) := mul_nonneg hs (exp_pos _).le
    rcases lt_or_ge x (-1.2) with he|he
    · apply le_trans _ hn
      unfold Q
      have hw : 0.95+0.17*x-0.47*x^2 ≤ 0.1 := by nlinarith
      linarith only [hh,mul_le_mul_of_nonneg_left hw (pow_nonneg ha.le 3),ha]
    rcases lt_or_ge x 0.7 with hz|hz
    · exact (lower_one hl hu he hz).trans
        (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-x^2/2)]) hs)
    rcases lt_or_ge x 1.6 with hs'|hs'
    · exact (lower_two hl hu hz hs').trans (mul_le_mul_of_nonneg_left (exp_two x) hs)
    apply le_trans _ hn
    unfold Q
    have hw : 0.95+0.17*x-0.47*x^2 ≤ 0.1 := by nlinarith
    linarith only [hh,mul_le_mul_of_nonneg_left hw (pow_nonneg ha.le 3),ha]
  have hs : Q a x ≤ -2*(a+x) := by
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hl
    obtain ⟨u,hu',rfl⟩ := exists_nonneg_add_of_le hx
    unfold Q
    rw [←sub_nonneg];ring_nf;positivity
  have ht : 0 ≤ a+x := by linarith
  have h₁ : -(a+x)*x^2 ≤ P a x := by
    unfold P
    linarith only [mul_nonneg (show 0 ≤ a^2-3 by nlinarith) ha.le,
      mul_nonneg (show 0 ≤ a^2-1 by nlinarith) (show 0 ≤ x by linarith)]
  have h₂ : x^2*exp (-x^2/2) ≤ 2 := by
    rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (x^2/2)]
  linarith only [hs,mul_le_mul_of_nonneg_left h₂ ht,mul_le_mul_of_nonneg_right h₁ (exp_pos (-x^2/2)).le]

#print axioms support
end AppendixE.End.Heat.Support
