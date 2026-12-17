import MOrderedCompressMean

/-! Reduce the interval interaction Γ to the two endpoints and the
weighted mean of its interior. The interior residual cancels from the
four minima, even with a zero mass or an empty interior. -/
noncomputable section
namespace MainPaper.Ordered
open Finset
set_option maxHeartbeats 1700000

private theorem left_loss (w g : ℕ → ℝ) {i j : ℕ} (h : i < j) (t : ℝ) :
    loss w g (Ico i j) t = loss w g (Ico (i+1) j) t + w i*(g i-t)^2 := by
  have he : Ico i j = insert i (Ico (i+1) j) := by
    ext k
    simp only [mem_Ico,mem_insert]
    omega
  unfold loss
  rw [he,sum_insert (by simp),add_comm]

private theorem right_loss (w g : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) (t : ℝ) :
    loss w g (Ico i (j+1)) t = loss w g (Ico i j) t + w j*(g j-t)^2 := by
  have he : Ico i (j+1) = insert j (Ico i j) := by
    ext k
    simp only [mem_Ico,mem_insert]
    omega
  unfold loss
  rw [he,sum_insert (by simp),add_comm]

private theorem augmented (w g : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ℕ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x y : ℝ) :
    IsLeast (Set.range fun t => loss w g s t + u*(x-t)^2 + v*(y-t)^2)
      (best w g s + (u*mass w s*(mean w g s-x)^2 + mass w s*v*(y-mean w g s)^2 +
        u*v*(y-x)^2)/(u+mass w s+v)) := by
  simp_rw [loss_split w g hw s]
  exact three_minimum hu (sum_nonneg (fun i _ => hw i)) hv _ _ _ _

theorem compress (w g : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {i j : ℕ} (hij : i < j) :
    Γ w g i j = form (w i) (mass w (Ico (i+1) j)) (w j) (g i)
      (mean w g (Ico (i+1) j)) (g j) := by
  let s := Ico (i+1) j
  let h := mean w g s
  let m := mass w s
  have h₁ : R w g i (j+1) = best w g s +
      (w i*m*(h-g i)^2 + m*w j*(g j-h)^2 + w i*w j*(g j-g i)^2)/(w i+m+w j) := by
    apply (minimum w g hw _).unique
    have he : loss w g (Ico i (j+1)) =
        fun t => loss w g s t + w i*(g i-t)^2 + w j*(g j-t)^2 := by
      funext t
      rw [right_loss w g hij.le,left_loss w g hij]
    rw [he]
    exact augmented w g hw s (hw i) (hw j) (g i) (g j)
  have h₂ : R w g i j = best w g s + w i*m*(h-g i)^2/(w i+m) := by
    apply (minimum w g hw _).unique
    have he : loss w g (Ico i j) = fun t => loss w g s t + w i*(g i-t)^2 :=
      funext (left_loss w g hij)
    rw [he]
    simpa only [zero_mul,mul_zero,add_zero] using
      augmented w g hw s (hw i) (le_refl 0) (g i) (g j)
  have h₃ : R w g (i+1) (j+1) = best w g s + m*w j*(g j-h)^2/(m+w j) := by
    apply (minimum w g hw _).unique
    have he : loss w g (Ico (i+1) (j+1)) = fun t => loss w g s t + w j*(g j-t)^2 :=
      funext (right_loss w g (show i+1 ≤ j from hij))
    rw [he]
    simpa only [zero_mul,mul_zero,add_zero,zero_add] using
      augmented w g hw s (le_refl 0) (hw j) (g i) (g j)
  rw [Γ,h₁,h₂,h₃]
  unfold R form h m s
  ring

#print axioms compress
end MainPaper.Ordered
