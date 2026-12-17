import ESeriesHeatTail

/-! The infinite remainder estimate of heat(d,L), prior to multiplying
by the exact constant from integrating the logistic kernel. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {a b A₀ B₀ u w : ℝ} {n k : ℕ}

theorem step {x y z : ℝ} (hs : u+w < 1) (hz : z ≤ u*y+w*x) :
    z + wait u w y z ≤ wait u w x y := by
  have hp : 0 < 1-u-w := by linarith only [hs]
  unfold wait
  field_simp
  linarith only [hz]

theorem major {f : ℕ → ℝ} (hp : ∀ i, 0 ≤ f i)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hs : u+w < 1) (hn : 1 ≤ n)
    (h : ∀ i, n ≤ i+1 → f (i+2) ≤ u*f (i+1)+w*f i) :
    Summable f ∧ (∑' i, f (i+(n+1))) ≤ wait u w (f (n-1)) (f n) := by
  have h₁ (j : ℕ) :
      (∑ i ∈ Finset.range j, f (i+(n+1))) + wait u w (f (j+n-1)) (f (j+n)) ≤
      wait u w (f (n-1)) (f n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := step hs (h (j+n-1) (by omega))
      rw [show j+n-1+1=j+n by omega,show j+n-1+2=j+(n+1) by omega] at ht
      rw [Finset.sum_range_succ,show j+1+n-1=j+n by omega,show j+1+n=j+(n+1) by omega]
      linarith only [ih,ht]
  have h₂ (j : ℕ) : (∑ i ∈ Finset.range j, f (i+(n+1))) ≤ wait u w (f (n-1)) (f n) := by
    have hn' : 0 ≤ wait u w (f (j+n-1)) (f (j+n)) := by
      unfold wait
      exact div_nonneg (add_nonneg (mul_nonneg (add_nonneg hu hw) (hp _))
        (mul_nonneg hw (hp _))) (by linarith only [hs])
    exact le_trans (le_add_of_nonneg_right hn') (h₁ j)
  exact ⟨(summable_nat_add_iff (n+1)).mp (summable_of_sum_range_le (fun _ => hp _) h₂),
    Real.tsum_le_of_sum_range_le (fun _ => hp _) h₂⟩

structure Small (a b A₀ B₀ : ℝ) (n k : ℕ) : Prop where
  shift : |a| ≤ A₀
  var : |b| ≤ B₀
  contraction : U A₀ n k+W B₀ n k < 1
  depth : 1 ≤ n

def tail (a b A₀ B₀ : ℝ) (n k : ℕ) :=
  wait (U A₀ n k) (W B₀ n k) (cost a b k (n-1)) (cost a b k n)

theorem Small.sum (h : Small a b A₀ B₀ n k) :
    Summable (cost a b k) ∧
    (∑' i, cost a b k (i+(n+1))) ≤ tail a b A₀ B₀ n k := by
  have hp := (abs_nonneg _).trans h.shift
  have hq := (abs_nonneg _).trans h.var
  exact major (cost_nn a b k) (by unfold U;positivity) (by unfold W;positivity)
    h.contraction h.depth (weighted h.shift h.var n k)

#print axioms Small.sum
end AppendixE.Series.Thermal
