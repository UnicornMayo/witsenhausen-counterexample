import BControl

/-! Passing from one- and two-sided projected error bounds to the exact
primitive terms used by the finite comparison. -/
noncomputable section
namespace AppendixB
open AppendixA AppendixC.Source.Book Set
set_option maxHeartbeats 1100000

variable {g : ℝ → ℝ} {s x : ℝ} {I : Type*}

lemma distance_charge {e d q : ℝ} (he : 0.34 ≤ e) (hc : d^2/25+e < 0.48)
    (hw : 0.34+0.36*q ≤ e) :
    0.34+(max (q+d) 0)^2/25 ≤ d^2/25+e := by
  rcases le_total (q+d) 0 with h|h
  · rw [max_eq_right h]; linarith [sq_nonneg d]
  rw [max_eq_left h]
  have hq : q < 0.4 := by linarith [sq_nonneg d]
  have hd : d < 2 := by nlinarith
  rcases le_total q 0 with hn|hn
  · linarith only [pow_le_pow_left₀ h (show q+d ≤ d by linarith) 2,he]
  linarith only [hw,mul_le_mul_of_nonneg_left hd.le hn,mul_le_mul_of_nonneg_left hq.le hn,hn]

namespace Family
variable {Z : Family g I} {i j : I}

theorem Between.from_left (hs : Z.Between x s) (hg : Estimator g)
    (hi : Left Z.z x i) : rightWing (Z.z i+Z.R i) x ≤ cost g x s := by
  have h := (hs.projected i (Or.inl hi)).trans (project_le hg _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr ((hs.same i).mp hi.1))] at h
  have hd := distance_charge (d:=s-x) hs.high.le
    (by linarith only [show (1/25)*(s-x)^2+risk g s < 0.48 from hs.low]) h
  rw [show Z.R i-(s-Z.z i)+(s-x)=Z.z i+Z.R i-x by ring] at hd
  unfold cost rightWing
  linarith only [hd]

theorem Between.from_right (hs : Z.Between x s) (hg : Estimator g)
    (hi : Right Z.z x i) : leftWing (Z.z i-Z.R i) x ≤ cost g x s := by
  have h := (hs.projected i (Or.inr hi)).trans (project_le hg _ _)
  have hsi : s < Z.z i := lt_of_not_ge fun hh => hi.1.not_ge ((hs.same i).mpr hh)
  rw [abs_of_neg (sub_neg.mpr hsi)] at h
  have hd := distance_charge (d:=x-s) hs.high.le
    (by linarith only [show (1/25)*(s-x)^2+risk g s < 0.48 from hs.low]) h
  rw [show Z.R i- -(s-Z.z i)+(x-s)=x-(Z.z i-Z.R i) by ring] at hd
  unfold cost leftWing
  linarith only [hd]

theorem Between.gap (hs : Z.Between x s) (hg : Estimator g)
    (hi : Left Z.z x i) (hj : Right Z.z x j) :
    Z.R i + Z.R j + 5/9 < Z.z j - Z.z i ∧
    distanceTerm (Z.z i+Z.R i) (Z.z j-Z.R j) x ≤ cost g x s := by
  have hl := hs.projected i (Or.inl hi)
  have hr := hs.projected j (Or.inr hj)
  have hsl := (hs.same i).mp hi.1
  have hsr : s < Z.z j := lt_of_not_ge fun hh => hj.1.not_ge ((hs.same j).mpr hh)
  rw [abs_of_nonneg (sub_nonneg.mpr hsl)] at hl
  rw [abs_of_neg (sub_neg.mpr hsr)] at hr
  have hd : Z.R i + Z.R j + 5/9 < Z.z j - Z.z i := by
    linarith only [hl,hr,project_sum_le hg hsl hsr.le,risk_small hs.low]
  refine ⟨hd,?_⟩
  unfold distanceTerm
  rcases le_total x (Z.z j-Z.R j) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simpa [rightWing] using hs.from_left hg hi
  · rw [max_eq_right (show Z.z i+Z.R i-x ≤ 0 by linarith)]
    simpa [leftWing,max_eq_left (sub_nonneg.mpr h)] using hs.from_right hg hj

theorem empty_bound (Z₀ : Family g (Fin 0)) (hg : Estimator g) (hx : |x| ≤ 20) :
    0.34 ≤ H g x := by
  rcases lt_or_ge (H g x) 0.48 with h|h
  · rcases Z₀.bellman hg hx h with ⟨i,_⟩|⟨s,hs,he⟩
    · exact Fin.elim0 i
    rw [value_eq hs,cost]
    linarith only [he.high,sq_nonneg (s-x)]
  · linarith
#print axioms Between.gap
#print axioms empty_bound
end Family
end AppendixB
