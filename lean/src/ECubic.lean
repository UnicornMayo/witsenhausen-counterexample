import AElement

/-! Sign reduction on a two-sided interval. This part of the comparison
does not require continuity, convexity or a polynomial representation of Q. -/
noncomputable section
namespace AppendixE.Cubic
set_option maxHeartbeats 1200000

def Test (a b c q r L : ℝ) : Prop :=
  let u := a + b*L
  let v := u + c*L^2
  0 < L ∧ u^2 < 4*a*v ∧ 0 < v + L^3*(q-r)

theorem quadratic {a u v : ℝ} (ha : 0 < a) (hd : u^2 < 4*a*v) (t : ℝ) :
    0 < a+u*t+v*t^2 := by
  by_cases he : t = 0
  · simpa [he] using ha
  apply pos_of_mul_pos_right _ ha.le
  nlinarith only [mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero he),sq_nonneg (2*a+u*t)]

theorem ray {a b c q r L h Q : ℝ} (ha : 0<a) (test : Test a b c q r L)
    (hh : 0 ≤ h) (hb : h ≤ L) (hq : q-r ≤ Q) :
    0 < a+b*h+c*h^2+h^3*Q := by
  obtain ⟨hp,hd,he⟩ := test
  let t := h/L
  have h₀ : 0 ≤ t := div_nonneg hh hp.le
  have h₁ : t ≤ 1 := (div_le_one hp).mpr hb
  have hm : h = L*t := (mul_div_cancel₀ _ hp.ne').symm
  let u := a+b*L
  let v := u+c*L^2
  have hv : 0 < v + L^3*Q := he.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hq (by positivity)))
  have hz : 0 < (1-t)*(a+u*t+v*t^2) + t^3*(v+L^3*Q) := by
    have ht : 0 < a+u*t+v*t^2 := quadratic ha hd t
    rcases h₁.eq_or_lt with h|h
    · rw [h]; simpa using hv
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ht) (by positivity)
  rw [hm]
  unfold v u at hz
  convert hz using 1
  ring

/-- Appendix E, comparison from a reference point, including both endpoints. -/
theorem comparison {a b c q r L R : ℝ} {F Q : ℝ → ℝ}
    (ha : 0 < a) (hl : Test a (-b) c (-q) r L) (hr : Test a b c q r R)
    (lo : ∀ h ∈ Set.Icc (-L) R, a+b*h+c*h^2+h^3*Q h ≤ F h)
    (bound : ∀ h ∈ Set.Icc (-L) R, |Q h-q| ≤ r) :
    ∀ h ∈ Set.Icc (-L) R, 0 < F h := by
  intro h hh
  obtain ⟨hx,hy⟩ := abs_le.mp (bound h hh)
  apply lt_of_lt_of_le _ (lo h hh)
  rcases le_total 0 h with hp|hp
  · exact ray ha hr hp hh.2 (by linarith)
  have e := ray ha hl (h:=-h) (Q:=-Q h) (by linarith) (by linarith [hh.1]) (by linarith)
  rw [show a+b*h+c*h^2+h^3*Q h = a+ -b*(-h)+c*(-h)^2+(-h)^3*(-Q h) by ring]
  exact e
#print axioms comparison
end AppendixE.Cubic
