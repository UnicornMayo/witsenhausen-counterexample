import CGrid

/-! Variable weight ratios, log-curvature, and a common damping factor. -/
open AppendixC.Source Finset Real MeasureTheory
noncomputable section
namespace GridTransfer
variable {Ω J : Type*} [Fintype Ω] [Fintype J]
variable {p : Law Ω} {q : Law J} {η d ν : ℝ} {D W : Ω → ℝ}

def budget (η ν b : ℝ) := η^2 * (b^2 + 2*ν*|b|) / 8

/-- Fixed-label estimate. The range of weights follows from the adjacent
position comparison in both directions. -/
theorem rounding_moment (hη : 0 < η) (hν : 0 ≤ ν)
    (h : Draw p η d D) (hw : ∀ i, 0 < W i)
    (hr : ∀ i j, W i ≤ W j * (1 + ν*η)) (b : ℝ) :
    p.avg (fun i => W i * exp (b * (D i-d))) ≤ p.avg W * exp (budget η ν b) := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ W (exists_point p)
  have hlo := law_floor p (f := W) (c := W j) fun i => hj i (mem_univ _)
  have hpos := (hw j).trans_le hlo
  have hz : p.avg (fun i => D i-d) = 0 := by rw [avg_shift, h.mean, sub_self]
  obtain ⟨m,hm⟩ := h.center
  have hc := Tilt.covariance (s := univ) (p := p.w) (z := fun i => D i-d)
    (η := η) (m := m) (w := W) (l := W j) (Δ := W j * (ν*η))
    hη (mul_nonneg (hw j).le (by positivity)) (fun i _ => p.nonneg i) (fun i _ => hm i) hz
    (fun i hi => ⟨hj i hi, by simpa only [mul_add,mul_one] using hr i j⟩)
  rw [p.total, one_mul] at hc
  have hrange (i : Ω) (_ : i ∈ univ) :
      (b*(D i-d)-b*m)^2 ≤ b^2*(η^2/4) := by
    rw [← mul_sub,mul_pow]
    exact mul_le_mul_of_nonneg_left (hm i) (sq_nonneg _)
  have H := Tilt.hoeffding (s := univ) (p := fun i => p.w i * W i)
    (z := fun i => b*(D i-d)) (fun i _ => mul_nonneg (p.nonneg i) (hw i).le) hpos hrange
  simp only [Law.avg, ← mul_assoc]
  refine H.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hpos.le)
  unfold Law.avg at hpos
  rw [← le_sub_iff_add_le, div_le_iff₀ hpos]
  have he : (∑ i, p.w i * W i * (b * (D i-d))) =
      b * (∑ i, p.w i * W i * (D i-d)) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  apply (le_abs_self _).trans
  rw [abs_mul]
  unfold Law.avg at hlo
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hc (abs_nonneg b),
    mul_le_mul_of_nonneg_right hlo (show 0 ≤ ν * η^2 * |b| by positivity)]

structure Kernel (p : Law Ω) (q : Law J) (η ν d : ℝ) (D : Ω → ℝ)
    (M : Ω → ℝ → ℝ) where
  w : Ω × J → ℝ
  pos : ∀ o, 0 < w o
  ratio : ∀ j i k, w (i,j) ≤ w (k,j) * (1+ν*η)
  θ : ℝ → ℝ → ℝ
  slope : ℝ → ℝ → ℝ
  curve : ℝ → ℝ → ℝ
  κ : ℝ → ℝ
  nonneg : ∀ y, 0 ≤ κ y
  deriv : ∀ i y t, t ∈ Set.Icc (0:ℝ) 1 →
    let x := d+t*(D i-d)
    HasDerivAt (θ y) (slope y x) x ∧ HasDerivAt (slope y) (curve y x) x ∧ curve y x ≤ κ y/4
  damp : ∀ i y, 0 ≤ M i y ∧ M i y ≤
    exp (-(η^2 * ((slope y d)^2 + 2*ν*|slope y d| + κ y)/8))

variable {M : Ω → ℝ → ℝ} (K : Kernel p q η ν d D M)

lemma Kernel.taylor (h : Draw p η d D) (i : Ω) (y : ℝ) :
    K.θ y (D i) ≤ K.θ y d + K.slope y d * (D i-d) + K.κ y * η^2/8 := by
  let z := D i-d
  have hz : z^2 ≤ η^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.bounds i) 2
  have hd (t : ℝ) : HasDerivAt (fun u => d+u*z) z t := by
    simpa using! (((hasDerivAt_id' t).mul_const z).const_add d)
  have hh := Tilt.taylor (f := fun t => K.θ y (d+t*z))
    (g := fun t => K.slope y (d+t*z)*z) (k := fun t => K.curve y (d+t*z)*z*z)
    (C := K.κ y/4*η^2)
    (fun t ht => (K.deriv i y t ht).1.comp (h := fun u => d+u*z) t (hd t))
    (fun t ht => ((K.deriv i y t ht).2.1.comp (h := fun u => d+u*z) t (hd t)).mul_const z)
    (fun t ht => by
      rw [mul_assoc, ← sq]
      exact mul_le_mul (K.deriv i y t ht).2.2 hz (sq_nonneg _) (by have := K.nonneg y; positivity))
  simp only [one_mul,zero_mul,add_zero,z,add_sub_cancel] at hh
  linarith only [hh]

def Kernel.original (y : ℝ) := (p.pair q).avg K.w * exp (K.θ y d)
def Kernel.raw (o : Ω × J) (y : ℝ) := K.w o * exp (K.θ y (D o.1))

lemma Kernel.orig_pos (y : ℝ) : 0 < K.original y := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ K.w (exists_point (p.pair q))
  exact mul_pos ((K.pos j).trans_le (law_floor _ fun i => hj i (mem_univ _))) (exp_pos _)

theorem Kernel.endpoint (hη : 0 < η) (hν : 0 ≤ ν) (h : Draw p η d D) (y : ℝ) :
    (p.pair q).avg (fun o => M o.1 y * K.raw o y) ≤ K.original y := by
  let b := K.slope y d
  let C := exp (K.θ y d - budget η ν b)
  have hC : 0 < C := exp_pos _
  have htilt : (p.pair q).avg (fun o => K.w o * exp (b*(D o.1-d))) ≤
      (p.pair q).avg K.w * exp (budget η ν b) := by
    rw [avg_swap,avg_swap p q K.w]
    unfold Law.avg
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rounding_moment (W := fun i => K.w (i,j)) hη hν h (fun i => K.pos _) (K.ratio j) b)
      (q.nonneg j)
  calc
    _ ≤ (p.pair q).avg (fun o => C * (K.w o * exp (b*(D o.1-d)))) := by
      apply Law.mono
      intro o
      have hw := K.pos o
      have he : M o.1 y * exp (K.θ y (D o.1)) ≤ C * exp (b*(D o.1-d)) := by
        refine (mul_le_mul_of_nonneg_right (K.damp o.1 y).2 (exp_pos _).le).trans ?_
        unfold C budget b
        rw [← exp_add, ← exp_add, exp_le_exp]
        linarith only [K.taylor h o.1 y]
      unfold raw
      linarith only [mul_le_mul_of_nonneg_left he hw.le]
    _ ≤ C * ((p.pair q).avg K.w * exp (budget η ν b)) := by
      rw [avg_scale]
      exact mul_le_mul_of_nonneg_left htilt hC.le
    _ = _ := by unfold C original; rw [exp_sub]; field_simp
end GridTransfer
