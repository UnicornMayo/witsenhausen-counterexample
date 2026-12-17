import TiltWitness
import Consequences
import SourceActual
import SourceApplied

/-! Passing is a property of the drawn path. Equal prices do not identify paths. -/
noncomputable section
namespace AppendixC.Source
open Grid Finset MeasureTheory

lemma empty_case [Grid.Receipts] : scaled (Grid.empty-Grid.delta) ≤ ∫ _ : ℝ, (0.34:ℝ) ∂sourceMeasure := by
  have hs : ((1999871702:ℤ):ℝ)/S ≤ ∫ _ : ℝ, (1:ℝ) ∂sourceMeasure := by
    have h := Finset.sum_le_sum (s:=univ) (fun i _ => accurate_hat SourceBox.actual_source i)
    rw [← integral_finsetSum _ (fun i _ => source_integrable i), ← Finset.sum_div,
      ← Int.cast_sum, nodeMass_total, actual_hatTotal] at h
    apply h.trans_eq
    apply integral_congr_ae
    filter_upwards [source_support] with x hx
    obtain ⟨q,hq,_⟩ := hat_law hx
    exact hq ▸ q.total
  rw [integral_const,smul_eq_mul,mul_one] at hs
  rw [integral_const, smul_eq_mul]
  norm_num [Grid.empty,Grid.delta,Grid.low,Grid.total,S,Grid.scaled] at hs ⊢
  linarith only [hs]

namespace Book
variable {I : Type*} [DecidableEq I] [Fintype I] (B : Book I) {a b : I}

/-- Signed integer net price, at the graph scale of 4·10^18. -/
def billNet (a b : I) (o : B.Outcome) :=
  B.sourceOnly inputs a b o + B.extra inputs o - Grid.delta

def Violates (a b : I) (o : B.Outcome) : Prop :=
  330 ≤ (B.vertex o a).1.val ∨ (B.vertex o b).1.val ≤ 630 ∨
  ∃ e ∈ B.edges,
    let u := B.vertex o e.1
    let v := mirror (B.vertex o e.2)
    (tested u v ∧ ¬passes u v) ∨ (tested v u ∧ ¬passes v u)

def success (a b : I) (o : B.Outcome) : Bool := by
  classical
  exact if B.Violates a b o then false else true

theorem fail_witness (p : Chain I univ B.edges a b) (o : B.Outcome)
    (hf : B.Violates a b o) : Fail (make inputs) (B.billNet a b o) := by
  have H := B.witnesses p inputs o
  rcases hf with hs|hs|⟨e,he,edge⟩
  · exact .inl (.inr (.inr ⟨_,hs,H.1⟩))
  · exact .inl (.inr (.inl ⟨_,hs,H.2.1⟩))
  have cross := H.2.2 e he
  rcases edge with ⟨ht,hp⟩|⟨ht,hp⟩
  · by_cases hl : 200 ≤ Grid.sep (B.vertex o e.1) (mirror (B.vertex o e.2))
    · exact .inr (.inl ⟨_,_,ht,hl,.inl cross⟩)
    · exact .inr (.inr ⟨_,_,ht,⟨not_le.mp hl,hp⟩,.inl cross⟩)
  · by_cases hl : 200 ≤ Grid.sep (mirror (B.vertex o e.2)) (B.vertex o e.1)
    · exact .inr (.inl ⟨_,_,ht,hl,.inr cross⟩)
    · exact .inr (.inr ⟨_,_,ht,⟨not_le.mp hl,hp⟩,.inr cross⟩)

theorem passing_probability [Grid.Receipts] (p : Chain I univ B.edges a b)
    (budget : B.law.avg (fun o => scaled (B.billNet a b o)) ≤ 0.16692231009566) :
    0.2231 < B.law.avg (fun o => if B.success a b o then 1 else 0) ∧
    B.law.avg (fun o => scaled (B.billNet a b o)) - 0.1665333834297198835 < 0.000389 := by
  apply exact_graph.passing _ _ _ (B.complete_charge p inputs) _ budget
  intro o ho
  apply B.fail_witness p o
  simpa [success] using ho

theorem pass_exists [Grid.Receipts] (p : Chain I univ B.edges a b)
    (budget : B.law.avg (fun o => scaled (B.billNet a b o)) < 0.1670340399629289185) :
    ∃ o, 0 < B.law.w o ∧ ¬ B.Violates a b o := by
  by_contra! hz
  have h : B.law.avg (fun _ => 0.1670340399629289185) ≤
      B.law.avg (fun o => scaled (B.billNet a b o)) := by
    apply Finset.sum_le_sum
    intro o _
    rcases (B.law.nonneg o).eq_or_lt with ho|ho
    · simp [← ho]
    exact mul_le_mul_of_nonneg_left
      (scaled_bound (exact_graph.failures.2 _ (B.fail_witness p o (hz o ho)))
        (by norm_num)) ho.le
  rw [Law.avg,← Finset.sum_mul,B.law.total,one_mul] at h
  exact (not_le_of_gt budget) h

#print axioms passing_probability
#print axioms empty_case
end Book
end AppendixC.Source
