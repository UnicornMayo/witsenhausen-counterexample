import SourceMarks
import TiltFinite
import Mathlib.Analysis.Convex.Jensen

/-! Common uniform rounding at arbitrary step, including gap interpolation. -/
open AppendixC.Source Finset
noncomputable section
namespace GridTransfer
variable {Ω J : Type*} [Fintype Ω] [Fintype J]

lemma avg_const (p : Law Ω) (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [Law.avg, ← sum_mul, p.total, one_mul]

lemma avg_scale (p : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    p.avg (fun i => c * f i) = c * p.avg f := by
  simpa using p.affine 0 c f

lemma avg_shift (p : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    p.avg (fun i => f i - c) = p.avg f - c := by
  simp only [Law.avg, mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul]

lemma avg_swap (p : Law Ω) (q : Law J) (f : Ω × J → ℝ) :
    (p.pair q).avg f = q.avg (fun j => p.avg (fun i => f (i,j))) := by
  rw [Law.pair_avg]
  simp only [Law.avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma exists_point (p : Law Ω) : (univ : Finset Ω).Nonempty := by
  by_contra h
  have h' := p.total
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h'
  exact zero_ne_one h'

structure Draw (p : Law Ω) (η d : ℝ) (D : Ω → ℝ) : Prop where
  mean : p.avg D = d
  diam : ∀ i j, D i ≤ D j + η

variable {p : Law Ω} {η d : ℝ} {D : Ω → ℝ}

lemma Draw.bounds (h : Draw p η d D) (i : Ω) : |D i - d| ≤ η := by
  have lo := law_floor p (f := D) (c := D i - η) fun j => sub_le_iff_le_add.mpr (h.diam i j)
  have hi := p.mono (f := D) (g := fun _ => D i + η) fun j => h.diam j i
  rw [avg_const, h.mean] at hi
  rw [h.mean] at lo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma Draw.center (h : Draw p η d D) :
    ∃ m : ℝ, ∀ i, (D i - d - m)^2 ≤ η^2/4 := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ D (exists_point p)
  refine ⟨D j - d + η/2, fun i => ?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr (hj i (mem_univ _)))
    (sub_nonneg.mpr (h.diam i j))]

lemma Draw.variance (h : Draw p η d D) :
    p.avg (fun i => (D i - d)^2) ≤ η^2/4 := by
  obtain ⟨m,hm⟩ := h.center
  have hx := p.mono (f := fun i => (D i-d)^2)
    (g := fun i => η^2/4 + 2*m*(D i-d)) fun i => by linarith only [hm i, sq_nonneg m]
  rwa [p.affine _ _ (fun i => D i - d), avg_shift, h.mean, sub_self, mul_zero, add_zero] at hx

lemma Draw.second (h : Draw p η d D) :
    p.avg (fun i => D i ^ 2) ≤ d^2 + η^2/4 := by
  have h' := h.variance
  have e : p.avg (fun i => (D i-d)^2) = p.avg (fun i => D i^2) - 2*d*p.avg D + d^2 := by
    unfold Law.avg
    simp only [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [← sum_mul, p.total, one_mul, mul_sum]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  rw [e, h.mean] at h'
  linarith

def pos (η : ℝ) (k : ℤ) (α : ℝ) := η * ((k:ℝ) + α)
def snap (η : ℝ) (k : ℤ) (α t : ℝ) := η * (rounded k α t : ℝ)

variable {t : Ω → ℝ} {α β : ℝ}
lemma grid_draw (k : ℤ) (hη : 0 ≤ η)
    (hα : p.avg (fun i => if t i < α then 1 else 0) = α) :
    Draw p η (pos η k α) (fun i => snap η k α (t i)) := by
  constructor
  · unfold pos snap
    rw [avg_scale, rounded_mean p k hα]
  · intro i j
    unfold snap rounded
    split_ifs <;> push_cast <;> linarith

lemma gap_draw (m n : ℤ) (hη : 0 ≤ η)
    (hα : p.avg (fun i => if t i < α then 1 else 0) = α)
    (hβ : p.avg (fun i => if t i < β then 1 else 0) = β) :
    Draw p η (pos η n β - pos η m α) (fun i => snap η n β (t i) - snap η m α (t i)) := by
  constructor
  · have ha := (grid_draw m hη hα).mean
    have hb := (grid_draw n hη hβ).mean
    rw [← ha, ← hb]
    simp only [Law.avg, mul_sub, sum_sub_distrib]
  · intro i j
    have hi : (rounded n β (t i):ℝ) - rounded m α (t i) ≤
        (rounded n β (t j):ℝ) - rounded m α (t j) + 1 := by
      exact_mod_cast adjacent m n α β (t i) (t j)
    unfold snap
    linarith only [mul_le_mul_of_nonneg_left hi hη]

lemma interpolate_gap {k : ℤ} {idx : Ω → ℤ} (F : ℤ → ℝ) (cost : Ω → ℝ)
    (hη : 0 < η) (hmean : p.avg (fun i => η * (idx i:ℝ)) = d)
    (hidx : ∀ i, idx i = k ∨ idx i = k+1) (hf : ∀ i, F (idx i) ≤ cost i) :
    (1 - (d/η - k)) * F k + (d/η - k) * F (k+1) ≤ p.avg cost := by
  rw [avg_scale] at hmean
  have h : d/η = p.avg (fun i => (idx i:ℝ)) :=
    (div_eq_iff hη.ne').mpr (by rw [← hmean, mul_comm])
  let A := F k - (k:ℝ)*(F (k+1)-F k)
  have he := p.mono (f := fun i => A + (F (k+1)-F k)*(idx i:ℝ)) (g := cost) fun i =>
    le_trans (b := F (idx i)) (by
      unfold A
      rcases hidx i with hi|hi <;> rw [hi] <;> push_cast <;> exact le_of_eq (by ring)) (hf i)
  rw [p.affine _ _ (fun i => (idx i:ℝ)), ← h] at he
  unfold A at he
  linarith only [he]
end GridTransfer
