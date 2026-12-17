import MBudgetBase

/-! Count each interior target once by combining its two adjacent charges.
With no adjacent pairs there is just one nonnegative target cost. -/
noncomputable section
namespace MainPaper.Budget

theorem count_pairs {n : ℕ} (L R : Fin n → ℝ) (C : Fin (n+1) → ℝ)
    (hn : ∀ i, 0 ≤ C i) (hl : ∀ i, L i ≤ C i.castSucc)
    (hr : ∀ i, R i ≤ C i.succ)
    (hp : ∀ i j : Fin n, i.succ = j.castSucc → R i + L j ≤ C i.succ) :
    ∑ i, (L i + R i) ≤ ∑ i, C i := by
  cases n with
  | zero =>
    simpa only [Finset.univ_eq_empty,Finset.sum_empty] using
      (Finset.sum_nonneg (s:=Finset.univ) (f:=C) fun i _ => hn i)
  | succ n =>
    have hm : (∑ i : Fin n, (R i.castSucc + L i.succ)) ≤ ∑ i : Fin n, C i.castSucc.succ := by
      apply Finset.sum_le_sum
      intro i _
      exact hp i.castSucc i.succ (Fin.succ_castSucc i)
    rw [Finset.sum_add_distrib] at hm
    rw [Finset.sum_add_distrib,Fin.sum_univ_succ L,Fin.sum_univ_castSucc R,
      Fin.sum_univ_succ C,Fin.sum_univ_castSucc (fun i => C i.succ)]
    have he : L 0 ≤ C 0 := hl 0
    linarith only [he,hm,hr (Fin.last n)]

#print axioms count_pairs
end MainPaper.Budget
