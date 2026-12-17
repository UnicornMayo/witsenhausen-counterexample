import XBellman

/-! E.3. Odd potentials with a free choice of terminal step. A certificate
uses one function on the line, including a single anchored value at zero. -/
noncomputable section
namespace WitsExt.SplitData
variable (P : WitsExt.SplitData)

structure Split (ψ : ℝ → ℝ) : Prop where
  odd : ∀ x, ψ (-x) = -ψ x
  step_ineq : ∀ {x y}, P.edge x y → ψ y - ψ x ≤ P.c x y
  terminal : ∀ {x}, P.stop x → -ψ x ≤ P.b x

def Tests : Prop :=
  0 ≤ P.value 0 ∧ ∀ a y, 0 < a → P.edge (-a) y →
    0 ≤ P.value a + P.c (-a) y + P.value y

def canonical (x : ℝ) : ℝ :=
  if 0 < x then -P.value x else if x < 0 then P.value (-x) else 0

variable {P} {x y : ℝ} {ψ : ℝ → ℝ}

theorem Split.path (hψ : P.Split ψ) {t : ℝ} (h : P.Run x t) : -ψ x ≤ t := by
  induction h with
  | last hs => exact hψ.terminal hs
  | next he _ ih => linarith only [ih,hψ.step_ineq he]

theorem Split.lower (hψ : P.Split ψ) (hr : P.Reaches) (hx : x ∈ P.S)
    (hx0 : 0 ≤ x) : -ψ x ≤ P.value x :=
  le_value hr hx hx0 fun _ h => hψ.path h

theorem Split.tests (hψ : P.Split ψ) (hr : P.Reaches) : P.Tests := by
  constructor
  · have hz := hψ.odd 0
    rw [neg_zero] at hz
    linarith only [hz,hψ.lower hr P.zero le_rfl]
  intro a y ha he
  obtain ⟨hl,hy,hy0,_⟩ := P.moves he
  have ha' := P.refl hl
  rw [neg_neg] at ha'
  linarith only [hψ.odd a, hψ.step_ineq he, hψ.lower hr ha' ha.le, hψ.lower hr hy hy0.le]

theorem canonical_pos (hx : 0 < x) : P.canonical x = -P.value x := by
  simp [canonical,hx]

theorem canonical_zero : P.canonical 0 = 0 := by simp [canonical]

theorem canonical_odd (x : ℝ) : P.canonical (-x) = -P.canonical x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · simp [canonical,hx,hx.not_gt]
  · simp [canonical]
  · simp [canonical,hx,hx.not_gt]

theorem Tests.split (h : P.Tests) (hr : P.Reaches) : P.Split P.canonical := by
  refine ⟨canonical_odd,?_,?_⟩
  · intro x y he
    rw [canonical_pos (P.moves he).2.2.1]
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · have ht := h.2 (-x) y (neg_pos.mpr hx) (by simpa using he)
      rw [neg_neg] at ht
      simp only [canonical, ite_eq_right hx.not_gt, ite_eq_left hx]
      linarith only [ht]
    · rw [canonical_zero]
      linarith only [h.1,edge_bound hr he]
    · rw [canonical_pos hx]
      linarith only [edge_bound hr he]
  · intro x hs
    rcases (P.allowed hs).2.eq_or_lt with hx|hx
    · subst x
      rw [canonical_zero,neg_zero]
      exact h.1.trans (stop_bound hs)
    rw [canonical_pos hx,neg_neg]
    exact stop_bound hs

/-- Proposition E.3, both directions, with an explicit minimizing split. -/
theorem boundary_split (hr : P.Reaches) : (∃ ψ, P.Split ψ) ↔ P.Tests :=
  ⟨fun ⟨_,h⟩ => h.tests hr, fun ht => ⟨_,ht.split hr⟩⟩

theorem canonical_le (hr : P.Reaches) (hψ : P.Split ψ) (hx : x ∈ P.S)
    (hx0 : 0 ≤ x) : P.canonical x ≤ ψ x := by
  rcases hx0.eq_or_lt with h|h
  · subst x
    have hz := hψ.odd 0
    rw [neg_zero] at hz
    rw [canonical_zero]
    linarith only [hz]
  rw [canonical_pos h]
  linarith only [hψ.lower hr hx hx0]

#print axioms boundary_split
#print axioms canonical_le
end WitsExt.SplitData
