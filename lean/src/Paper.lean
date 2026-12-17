import CompleteEnvelope
import SourceList
import Events
import TiltWindows

/-!
# Appendix C for real marked lists

The theorem takes the real marked list produced by the preceding sections
and Grid.Receipts for the concrete integer tables. Certified.lean supplies
these finite facts. The upper budget
appears only as a hypothesis of the probability and spacing implications.
-/
noncomputable section
namespace AppendixC.Source
open Grid Finset MeasureTheory
variable {I : Type*} [Fintype I] [DecidableEq I]

namespace Book
variable (B : Book I) (a b : I)

def comparison :=
  (∫ x, B.envelope a b B.trueR x ∂sourceMeasure) + B.trueCredit inputs

def average := B.law.avg (fun o => scaled (B.billNet a b o))

def passMass := B.law.avg (fun o => if B.success a b o then 1 else 0)

/-- Simultaneous failure tests on the same path draw. -/
theorem failure_bound [Grid.Receipts] (h : Chain I univ B.edges a b) :
    0.1665333834297198835 +
      (1-B.passMass a b)*(0.1670340399629289185-0.1665333834297198835) ≤
      B.average a b := by
  have lb : B.law.avg (fun o =>
      0.1670340399629289185 + (0.1665333834297198835-0.1670340399629289185) *
        (if B.success a b o then 1 else 0)) ≤ B.average a b := by
    apply B.law.mono
    intro o
    cases he : B.success a b o
    · have fail : B.Violates a b o := by simpa [success] using he
      have hz := exact_graph.failures.2 _ (B.fail_witness h o fail)
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      exact scaled_bound hz (by norm_num)
    · have hz := exact_graph.all.2 _ (B.complete_charge h inputs o)
      simp only [↓reduceIte,mul_one,add_sub_cancel]
      exact scaled_bound hz (by norm_num)
  rw [B.law.affine _ _ (fun o => if B.success a b o then 1 else 0)] at lb
  unfold passMass
  linarith only [lb]

structure Conclusion : Prop where
  admissible : ∀ o, CompleteAt (make inputs) (B.billNet a b o)
  pathMin : 0.1665333834297198835 ≤ B.average a b
  transfer : B.average a b ≤ B.comparison a b
  simultaneous : 0.1665333834297198835 +
    (1-B.passMass a b)*(0.1670340399629289185-0.1665333834297198835) ≤ B.average a b
  existsPass : B.comparison a b < 0.1670340399629289185 →
    ∃ o, 0 < B.law.w o ∧ ¬B.Violates a b o
  probability : B.comparison a b ≤ 0.16692231009566 →
    0.2231 < B.passMass a b ∧ B.average a b - 0.1665333834297198835 < 0.000389
  inner : B.comparison a b ≤ 0.16692231009566 → ∀ e ∈ B.edges,
    (B.A e.1).site ≤ 4.75 → -4.75 ≤ (B.A e.2).site →
      6.341 < (B.A e.2).site - (B.A e.1).site ∧
      6.01 < 0.955 * ((B.A e.2).site - (B.A e.1).site - 3.50/76)
  outer : B.comparison a b ≤ 0.16692231009566 → ∀ e ∈ B.edges,
    (B.A e.1).site ≤ 7.50 → -7.50 ≤ (B.A e.2).site →
      6.156 < (B.A e.2).site - (B.A e.1).site ∧
      5.77 < 0.953 * ((B.A e.2).site - (B.A e.1).site - 7.50/76)

theorem conclusions [Grid.Receipts] (h : Chain I univ B.edges a b) : B.Conclusion a b := by
  have he (o : B.Outcome) :
      scaled (B.billNet a b o) = net (B.sourceOnly inputs a b o + B.extra inputs o) := by
    rw [← net_eq,billNet,Int.sub_add_cancel]
  have hb : B.average a b ≤ B.comparison a b := by
    unfold average
    simp_rw [he]
    exact B.chain_transfer h
  have hm : 0.1665333834297198835 ≤ B.average a b := by
    have hx := B.law.mono (f:= fun _ => 0.1665333834297198835)
      (g:=fun o => scaled (B.billNet a b o)) (fun o => by rw [he]; exact B.lower_net h o)
    simpa only [Law.avg,← sum_mul,B.law.total,one_mul,average] using hx
  exact ⟨B.complete_charge h inputs,hm,hb,B.failure_bound a b h,
    fun bgt => B.pass_exists h (hb.trans_lt bgt),
    fun bgt => B.passing_probability h (hb.trans bgt),
    fun bgt e he hl hr => B.inner_window h e he hl hr (hb.trans bgt),
    fun bgt e he hl hr => B.outer_window h e he hl hr (hb.trans bgt)⟩

/-- The actual harmonic integral, with the full or masked likelihoods
at the true real locations. No graph prices occur in this expression. -/
theorem comparison_eq :
    B.comparison a b =
      (∫ x, B.envelope a b B.trueR x ∂sourceMeasure) +
      ((∑ e ∈ B.edges, ((B.A e.2).site - (B.A e.1).site)^2 *
        ∫ y : ℝ, Tilt.harmonic (B.signal inputs e.1 y) (B.signal inputs e.2 y)) -
      ∑ i, B.trueW inputs i * B.trueMark i) := by
  unfold comparison
  rw [B.trueCredit_eq]

end Book

/-- Public entry point for a finite nonempty ordered list of arbitrary real
positions and marks. The input chain imposes the order of its adjacent pairs. -/
theorem appendixC [Grid.Receipts] (z ξ : I → ℝ) (A : I → Bool) (edges : Finset (I × I)) (a b : I)
    (path : Chain I univ edges a b)
    (hz : ∀ i, |z i| ≤ 24)
    (hA : ∀ i, A i = true → 0 ≤ ξ i ∧ ξ i ≤ 0.12)
    (hC : ∀ i, A i = false → 0.11 ≤ ξ i ∧ ξ i ≤ 0.34)
    (hsep : ∀ e ∈ edges, 3.60 < z e.2 - z e.1)
    (hsepA : ∀ e ∈ edges, A e.1 = true ∨ A e.2 = true → 4.20 < z e.2 - z e.1) :
    let B := Book.ofReal z ξ A edges hz hA hC hsep hsepA
    (∀ i, (B.A i).site = z i) ∧ (∀ i, B.trueMark i = ξ i) ∧
      (∀ i, (B.A i).mask = A i) ∧ B.Conclusion a b := by
  exact ⟨Book.ofReal_site _ _ _ _ _ _ _ _ _, Book.ofReal_mark _ _ _ _ _ _ _ _ _,
    fun _ => rfl, Book.conclusions _ a b path⟩

#print axioms Book.failure_bound
#print axioms appendixC
end AppendixC.Source
