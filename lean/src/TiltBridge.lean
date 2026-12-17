import TiltIntegral
import TiltWeight
import SourceMarks

/-!
# Common location and mark draws for Gaussian weights

The common threshold law gives the location errors. The per-mark endpoint
weight is the integer Gaussian floor at the rounded location, divided by S.
-/

namespace AppendixC.Source
open Finset
noncomputable section

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

def Law.toTilt (p : Law Ω) : Tilt.Law Ω where
  s := univ
  p := p.w
  nn := fun i _ => p.nonneg i
  total := p.total

theorem Law.nonempty (p : Law Ω) : (univ : Finset Ω).Nonempty := by
  by_contra! h
  have ht := p.total
  rw [h, sum_empty] at ht
  norm_num at ht

/-- A general integer gap, preserving its mean and changing by at most one. -/
def Law.gapDraw (p : Law Ω) {gap : Ω → ℤ} {d : ℝ}
    (hmean : p.avg (fun i => (gap i : ℝ)) = 20*d)
    (hadj : ∀ i j, gap i ≤ gap j + 1) : Tilt.Draw Ω where
  toLaw := p.toTilt
  z i := (gap i : ℝ) / 20 - d
  m := ((↑((univ.image gap).min' (p.nonempty.image gap)) : ℝ) + 1/2)/20 - d
  mean := by
    change (∑ i : Ω, p.w i * ((gap i : ℝ)/20 - d)) = 0
    unfold Law.avg at hmean
    simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div, ← sum_mul, p.total, hmean]
    ring
  width := by
    intro i _
    let k := (univ.image gap).min' (p.nonempty.image gap)
    have hk : k ≤ gap i := min'_le _ _ (mem_image_of_mem gap (mem_univ i))
    have hh : gap i ≤ k+1 := by
      obtain ⟨j, _, hj⟩ := mem_image.mp (min'_mem _ (p.nonempty.image gap))
      exact (hadj i j).trans (by rw [hj])
    have h₀ : (k:ℝ) ≤ gap i := by exact_mod_cast hk
    have h₁ : (gap i:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hh
    change ((gap i:ℝ)/20-d - (((k:ℝ)+1/2)/20-d))^2 ≤ (1/20:ℝ)^2/4
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)]

theorem Law.gap_avg (p : Law Ω) (q : Law J) {gap : Ω → ℤ} {d : ℝ}
    (hmean : p.avg (fun i => (gap i : ℝ)) = 20*d)
    (hadj : ∀ i j, gap i ≤ gap j + 1) (f : J → Ω → ℝ) :
    Tilt.avg (p.gapDraw hmean hadj) q.toTilt f =
      (p.pair q).avg (fun a => f a.2 a.1) := by
  change (∑ j : J, q.w j * ∑ i : Ω, p.w i * f j i) = _
  rw [Law.pair_avg]
  unfold Law.avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A location that remains in the finite graph. -/
structure GridSite where
  n : ℤ
  a : ℝ
  lo : 0 ≤ a
  hi : a < 1
  window : |(n:ℝ)+a| ≤ 480
  mask : Bool

def GridSite.site (A : GridSite) := ((A.n:ℝ)+A.a)/20
def GridSite.draw (A : GridSite) (z : ℝ) := rounded A.n A.a z

theorem GridSite.bounded (A : GridSite) {z : ℝ} (hz : 0 ≤ z) :
    |A.draw z| ≤ 480 := by
  obtain ⟨hl, hu⟩ := abs_le.mp A.window
  have h₁ : (-481:ℤ) < A.n := by
    have h : (-481:ℝ) < A.n := by linarith only [A.hi, hl]
    exact_mod_cast h
  have h₂ : A.n ≤ 480 := by
    have h : (A.n:ℝ) ≤ 480 := by linarith only [A.lo, hu]
    exact_mod_cast h
  rw [abs_le]
  unfold GridSite.draw rounded
  split
  · rename_i h
    have ht : A.n < 480 := by
      have hh : (A.n:ℝ) < 480 := by linarith only [hz, h, hu]
      exact_mod_cast hh
    omega
  · omega

theorem GridSite.adjacent (A : GridSite) (z w : ℝ) :
    |A.draw z - A.draw w| ≤ 1 := by
  rw [abs_le]
  unfold GridSite.draw rounded
  split_ifs <;> omega

def GridSite.W (A : GridSite) (m : J → ℤ) (z : Ω → ℝ) (j : J) (i : Ω) :=
  (Tilt.vertexWeight A.mask (m j) (A.draw (z i)) : ℝ) / (S:ℝ)

omit [Fintype Ω] [Fintype J] in
theorem GridSite.weight_pos (A : GridSite) {m : J → ℤ} {z : Ω → ℝ}
    (hm : ∀ j, m j ≤ 68) (hz : ∀ i, 0 ≤ z i) (j : J) (i : Ω) :
    0 < A.W m z j i := by
  have h := Tilt.vertex_lower A.mask (hm j) (A.bounded (hz i))
  apply div_pos _ (by norm_num [S])
  exact_mod_cast (by omega : 0 < Tilt.vertexWeight A.mask (m j) (A.draw (z i)))

omit [Fintype Ω] [Fintype J] in
theorem GridSite.weight_ratio (A : GridSite) {m : J → ℤ} {z : Ω → ℝ}
    (hm : ∀ j, m j ≤ 68) (hz : ∀ i, 0 ≤ z i) (j : J) (i k : Ω) :
    A.W m z j i ≤ A.W m z j k * (1+1/20) := by
  have h := Tilt.vertex_adjacent A.mask (hm j) (A.bounded (hz i))
    (A.bounded (hz k)) (A.adjacent (z i) (z k))
  unfold GridSite.W
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by norm_num [S])

def GridSite.asEndpoint (A : GridSite) (p : Law Ω) (q : Law J) {gap : Ω → ℤ} {d : ℝ}
    (hmean : p.avg (fun i => (gap i : ℝ)) = 20*d)
    (hadj : ∀ i j, gap i ≤ gap j + 1) {m : J → ℤ} {z : Ω → ℝ}
    (hm : ∀ j, m j ≤ 68) (hz : ∀ i, 0 ≤ z i) :
    Tilt.Endpoint (p.gapDraw hmean hadj) q.toTilt where
  w := A.W m z
  l j := (univ.image (A.W m z j)).min' (p.nonempty.image _)
  pos := by
    intro j _
    obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem _ (p.nonempty.image (A.W m z j)))
    exact hi ▸ A.weight_pos hm hz j i
  bounds := by
    intro j _ i _
    refine ⟨min'_le _ _ (mem_image_of_mem _ (mem_univ i)), ?_⟩
    obtain ⟨k, _, hk⟩ := mem_image.mp (min'_mem _ (p.nonempty.image (A.W m z j)))
    rw [← hk]
    exact A.weight_ratio hm hz j i k

end
end AppendixC.Source

