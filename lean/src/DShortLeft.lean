import DShort

/-! The same conclusions on the other side of the stationary action. -/
noncomputable section
namespace AppendixD
open AppendixA

variable {g : ℝ → ℝ} {m s x w : ℝ}

theorem displacement_left (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (ht : s ≤ m) (hu : m-s ≤ 0.59) :
    m-s ≤ 0.133*(m-x) ∧ (risk g m ≤ 0.11 → m-s ≤ 0.098*(m-x)) := by
  simpa only [reflect_risk,neg_sub_neg] using
    displacement (reflect_estimator hg) (m:=-m) (by rw [reflect_slope,hm,neg_zero])
      (by rwa [reflect_risk]) (reflect_minimum hs) (neg_le_neg ht) (by linarith)

theorem dichotomy_left (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (ht : s ≤ m)
    (hx : m-x ≤ 4.4 ∨ ∃ w, 3.6 < m-w ∧ m-w ≤ 8.06 ∧ risk g w ≤ 0.17) :
    (m-s < 0.59 ∧ risk g s < 0.30 ∧ m-s ≤ 0.133*(m-x) ∧
      (risk g m ≤ 0.11 → m-s ≤ 0.098*(m-x))) ∨ 3.0225 < m-s := by
  have hx' : -x- -m ≤ 4.4 ∨ ∃ w, 3.6 < w- -m ∧ w- -m ≤ 8.06 ∧ risk (reflect g) w ≤ 0.17 := by
    rcases hx with h|⟨v,h₁,h₂,hr⟩
    · exact .inl (by linarith)
    exact .inr ⟨-v,by linarith,by linarith,by rwa [reflect_risk]⟩
  simpa only [reflect_risk,neg_sub_neg] using
    dichotomy (reflect_estimator hg) (m:=-m) (by rw [reflect_slope,hm,neg_zero])
      (by rwa [reflect_risk]) (reflect_minimum hs) (neg_le_neg ht) hx'

theorem nearby_left (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (ht : s ≤ m) (hx : m-x ≤ 2.2) :
    m-s < 0.59 ∧ risk g s < 0.30 ∧ m-s ≤ 0.133*(m-x) ∧
      (risk g m ≤ 0.11 → m-s ≤ 0.098*(m-x)) := by
  simpa only [reflect_risk,neg_sub_neg] using
    nearby (reflect_estimator hg) (m:=-m) (by rw [reflect_slope,hm,neg_zero])
      (by rwa [reflect_risk]) (reflect_minimum hs) (neg_le_neg ht) (by linarith)

theorem short_sharp_left (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (ht : s ≤ m) (hu : m-s ≤ 0.59)
    (hw : 3.6 < m-w) (hD : m-w ≤ 7.7) (hr : risk g w ≤ 0.17) :
    risk g s < 0.27 := by
  simpa only [reflect_risk] using
    short_sharp (reflect_estimator hg) (m:=-m) (w:=-w) (by rw [reflect_slope,hm,neg_zero])
      (by rwa [reflect_risk]) (reflect_minimum hs) (neg_le_neg ht)
      (by linarith) (by linarith) (by linarith) (by rwa [reflect_risk])
#print axioms dichotomy_left
#print axioms nearby_left
#print axioms short_sharp_left
end AppendixD
