import MProjectionRisk
import MProjectionPair
import MProjectionSum
noncomputable section
namespace MainPaper.Budget
open MeasureTheory Finset
set_option maxHeartbeats 1300000

/-- There are n pairs for n+1 targets. Each pair uses the actual projected estimator. -/
theorem adjacent_projections {n : ℕ} {l h : Fin (n+1) → ℝ → ℝ} (d : Data l h)
    (ho : Monotone h) {g : ℝ → ℝ} (hg : MemLp g 2 (ν l))
    {w : Fin (n+1) → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ i : Fin n, Binary.harmonic (duo l i.castSucc i.succ) (duo h i.castSucc i.succ)
      (w i.castSucc) (w i.succ)) ≤ ∑ i, w i * risk l h i g := by
  let P := fun i : Fin n => proj h i.castSucc i.succ g
  let L := fun i : Fin n => w i.castSucc * risk l h i.castSucc (P i)
  let R := fun i : Fin n => w i.succ * risk l h i.succ (P i)
  have he (i : Fin n) := d.endpoints hg (ho (Fin.castSucc_lt_succ (i:=i)).le)
  apply le_trans (b := ∑ i, (L i + R i))
  · exact sum_le_sum fun i _ => d.pair_le Fin.castSucc_lt_succ (hw i.castSucc) (hw i.succ)
      (d.proj_mem hg i.castSucc i.succ)
  apply count_pairs L R _ (fun i => mul_nonneg (hw i) (d.risk_nonneg _ _))
    (fun i => mul_le_mul_of_nonneg_left (he i).1 (hw _))
    (fun i => mul_le_mul_of_nonneg_left (he i).2 (hw _))
  intro i j hij
  dsimp only [R,L,P]
  rw [←hij,←mul_add]
  exact mul_le_mul_of_nonneg_left (d.interior hg (ho Fin.castSucc_lt_succ.le)
    (ho (hij.le.trans Fin.castSucc_lt_succ.le))) (hw _)

#print axioms Data.interior
#print axioms Data.endpoints
#print axioms adjacent_projections
end MainPaper.Budget
