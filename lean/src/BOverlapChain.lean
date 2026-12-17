import BOverlap
import TiltPath

/-! On the ordered list used by Appendix C, at most one edge exits and at
most one enters each site. This discharges both incidence conditions. -/
noncomputable section
namespace AppendixB
open AppendixA AppendixC.Source Finset
set_option maxHeartbeats 1500000

variable {I : Type*} [DecidableEq I]

theorem chain_endpoints {s : Finset I} {E : Finset (I × I)} {a b : I}
    (h : Chain I s E a b) :
    b ∈ s ∧ (∀ p ∈ E, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ b) ∧
    Set.InjOn Prod.fst (E : Set (I × I)) ∧ Set.InjOn Prod.snd (E : Set (I × I)) := by
  induction h with
  | first i => simp
  | @step s E a i j _ hj hnew ih =>
    obtain ⟨hi,hep,hl,hr⟩ := ih
    refine ⟨mem_insert_self _ _,?_,?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|h₁
      · exact ⟨mem_insert_of_mem hi,mem_insert_self _ _,fun h => hj (h ▸ hi)⟩
      obtain ⟨hp₁,hp₂,_⟩ := hep p h₁
      exact ⟨mem_insert_of_mem hp₁,mem_insert_of_mem hp₂,fun h => hj (h ▸ hp₁)⟩
    · rw [coe_insert,Set.injOn_insert (show (i,j) ∉ (E : Set (I × I)) from hnew)]
      refine ⟨hl,?_⟩
      rintro ⟨p,hp,he⟩
      exact (hep p hp).2.2 he
    · rw [coe_insert,Set.injOn_insert (show (i,j) ∉ (E : Set (I × I)) from hnew)]
      refine ⟨hr,?_⟩
      rintro ⟨p,hp,he⟩
      change p.2 = j at he
      exact hj (he ▸ (hep p hp).2.1)

theorem chain_credit_nonpos [Fintype I] (B : Book I) {a b : I}
    (h : Chain I univ B.edges a b) {t : Grid.Rows} (hw : Grid.adjacentCheck t = true)
    {g : ℝ → ℝ} (hg : Estimator g)
    (hm : ∀ i, (if (B.A i).mask then mark g (B.A i).site else risk g (B.A i).site) ≤
      B.trueMark i) : B.trueCredit t ≤ 0 :=
  trueCredit_nonpos B hw (chain_endpoints h).2.2.1 (chain_endpoints h).2.2.2 hg hm

#print axioms chain_credit_nonpos
end AppendixB
