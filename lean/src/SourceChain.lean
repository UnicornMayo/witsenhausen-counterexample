import SourceList
import TiltPath

/-! An explicit path on Fin (n+1). Only the adjacent physical
separations need to be supplied. -/
namespace AppendixC.Source
open Finset

namespace OrderedList

def edges (n : ℕ) : Finset (Fin (n+1) × Fin (n+1)) :=
  univ.filter (fun e => e.1.val+1 = e.2.val)

@[simp] theorem mem_edges {n : ℕ} {e : Fin (n+1) × Fin (n+1)} :
    e ∈ edges n ↔ e.1.val+1 = e.2.val := by simp [edges]

lemma index {n : ℕ} {e : Fin (n+1) × Fin (n+1)} (he : e ∈ edges n) :
    ∃ i : Fin n, e = (i.castSucc,i.succ) := by
  have h := mem_edges.mp he
  refine ⟨⟨e.1.val,by omega⟩,Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  exact h.symm

private def sites (n m : ℕ) := (univ : Finset (Fin (n+1))).filter (fun i => i.val ≤ m)
private def gaps (n m : ℕ) := (edges n).filter (fun e => e.2.val ≤ m)

private lemma init (n m : ℕ) (h : m ≤ n) :
    Chain (Fin (n+1)) (sites n m) (gaps n m) 0 ⟨m,by omega⟩ := by
  induction m with
  | zero =>
    have hs : sites n 0 = {0} := by
      ext i
      simp only [sites,mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.val_zero]
      omega
    have hg : gaps n 0 = ∅ := by
      ext e
      simp only [gaps,mem_filter,mem_edges,notMem_empty,iff_false]
      omega
    rw [hs,hg]
    exact Chain.first 0
  | succ m ih =>
    let i : Fin (n+1) := ⟨m,by omega⟩
    let j : Fin (n+1) := ⟨m+1,by omega⟩
    have hs : sites n (m+1) = insert j (sites n m) := by
      ext k
      simp only [sites,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,j]
      omega
    have hg : gaps n (m+1) = insert (i,j) (gaps n m) := by
      ext e
      simp only [gaps,mem_filter,mem_edges,mem_insert,Prod.ext_iff,Fin.ext_iff,i,j]
      omega
    have hj : j ∉ sites n m := by simp [sites,j]
    have he : (i,j) ∉ gaps n m := by simp [gaps,j]
    rw [hs,hg]
    exact Chain.step (ih (by omega)) hj he

theorem chain (n : ℕ) : Chain (Fin (n+1)) univ (edges n) 0 (Fin.last n) := by
  have hs : sites n n = univ := by
    ext i
    simp only [sites,mem_filter,mem_univ,true_and,iff_true]
    omega
  have hg : gaps n n = edges n := by
    ext e
    simp only [gaps,mem_filter]
    exact and_iff_left (by omega)
  have h := init n n le_rfl
  rw [hs,hg] at h
  exact h

/-- A nonempty sequence of marked sites needs no extra graph data.
Its type-specific tests use the two adjacent entries at each i. -/
theorem realize {n : ℕ} (z ξ : Fin (n+1) → ℝ) (A : Fin (n+1) → Bool)
    (hz : ∀ i, |z i| ≤ 24)
    (hA : ∀ i, A i = true → 0 ≤ ξ i ∧ ξ i ≤ 0.12)
    (hC : ∀ i, A i = false → 0.11 ≤ ξ i ∧ ξ i ≤ 0.34)
    (hsep : ∀ i : Fin n, 3.60 < z i.succ - z i.castSucc)
    (hsepA : ∀ i : Fin n, A i.castSucc = true ∨ A i.succ = true →
        4.20 < z i.succ - z i.castSucc) :
    ∃ B : Book (Fin (n+1)), B.edges = edges n ∧
      Chain (Fin (n+1)) univ B.edges 0 (Fin.last n) ∧
      (∀ i, (B.A i).site = z i) ∧ (∀ i, B.trueMark i = ξ i) ∧
      (∀ i, (B.A i).mask = A i) := by
  have hs : ∀ e ∈ edges n, 3.60 < z e.2 - z e.1 := by
    intro e he
    obtain ⟨i,rfl⟩ := index he
    exact hsep i
  have ht : ∀ e ∈ edges n, A e.1 = true ∨ A e.2 = true → 4.20 < z e.2 - z e.1 := by
    intro e he
    obtain ⟨i,rfl⟩ := index he
    exact hsepA i
  obtain ⟨B,hedges,hz',hm',ha'⟩ := Book.realize z ξ A (edges n) hz hA hC hs ht
  exact ⟨B,hedges,by rw [hedges]; exact chain n,hz',hm',ha'⟩

#print axioms realize
end OrderedList
end AppendixC.Source
