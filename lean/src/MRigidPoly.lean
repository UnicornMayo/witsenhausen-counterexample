import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Polynomial conclusion of Proposition 3.1. -/

noncomputable section

namespace MainPaper.Rigid

open Polynomial

/-- The complex extension of a real polynomial. -/
def cpoly (q : Polynomial ℝ) (z : ℂ) : ℂ := aeval z q

theorem cpoly_real (q : Polynomial ℝ) (x : ℝ) :
    cpoly q (x : ℂ) = (↑(q.eval x) : ℂ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) x q

theorem cpoly_diff (q : Polynomial ℝ) : Differentiable ℂ (cpoly q) :=
  q.differentiable_aeval

/-- An entire left inverse forces a real polynomial to be affine with nonzero slope.
On real inputs every inverse relation then recovers the original polynomial. -/
theorem polynomial_left {f : ℂ → ℂ} (hf : Differentiable ℂ f) (q : Polynomial ℝ)
    (he : ∀ z : ℂ, f (cpoly q z) = z) :
    q.natDegree = 1 ∧ (∃ a b : ℝ, a ≠ 0 ∧ ∀ t : ℝ, q.eval t = a*t+b) ∧
      ∀ x v : ℝ, f (v : ℂ) = (x : ℂ) → v = q.eval x := by
  have hcomp : f ∘ cpoly q = id := funext he
  have hn (z : ℂ) : aeval z q.derivative ≠ 0 := by
    have hc : HasDerivAt (f ∘ cpoly q)
        (deriv f (cpoly q z) * aeval z q.derivative) z :=
      (hf _).hasDerivAt.comp z (q.hasDerivAt_aeval z)
    rw [hcomp] at hc
    exact right_ne_zero_of_mul_eq_one (hc.unique (hasDerivAt_id z))
  have hd : q.derivative.degree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q.derivative h
    exact hn z hz
  have hq : q.natDegree = 1 := by
    have hnz : q.natDegree ≠ 0 := by
      intro h
      simp [derivative_of_natDegree_zero h] at hd
    have h0 : q.derivative.natDegree = 0 := natDegree_eq_of_degree_eq_some hd
    rw [natDegree_derivative] at h0
    omega
  obtain ⟨a, ha, b, hab⟩ := natDegree_eq_one.mp hq
  have heval (t : ℝ) : q.eval t = a*t+b := by simp [← hab]
  refine ⟨hq, ⟨a, b, ha, heval⟩, ?_⟩
  intro x v hv
  let t := (v - b) / a
  have ht : q.eval t = v := by
    rw [heval, mul_div_cancel₀ _ ha, sub_add_cancel]
  have htx : t = x := by
    apply Complex.ofReal_injective
    rw [← he (t : ℂ), cpoly_real, ht, hv]
  exact ht.symm.trans (congrArg (fun s => q.eval s) htx)

end MainPaper.Rigid
