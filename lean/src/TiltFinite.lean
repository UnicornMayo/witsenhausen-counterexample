import TiltMask

/-!
# Binary transfer before integration

Location and mark laws are independent finite draws. A mark outcome may itself
be a pair. No independence between the two endpoint weights is needed.
-/

namespace Tilt
open Real Finset
noncomputable section

def star (D : ℝ) := max (slopeBase (D-1/20)) (slopeBase (D+1/20))

theorem star_le {d z : ℝ} (hd : (1:ℝ)/10 < d) (hz : |z| ≤ 1/20) :
    slopeBase d ≤ star (d+z) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have ha : 0 < d+z-1/20 := by linarith
  have hb : d+z-1/20 ≤ d := by linarith
  have hc : d ≤ d+z+1/20 := by linarith
  have h₁ := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num) ha hb
  have h₂ := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num) (ha.trans_le hb) hc
  unfold star slopeBase
  refine max_le (le_max_of_le_left (le_max_of_le_left ?_))
    (le_max_of_le_right (le_max_of_le_right ?_))
  · linarith only [h₁]
  · linarith only [h₂, hc]

structure Law (ι : Type*) where
  s : Finset ι
  p : ι → ℝ
  nn : ∀ i ∈ s, 0 ≤ p i
  total : (∑ i ∈ s, p i) = 1

structure Draw (ι : Type*) extends Law ι where
  z : ι → ℝ
  m : ℝ
  mean : (∑ i ∈ s, p i * z i) = 0
  width : ∀ i ∈ s, (z i - m)^2 ≤ (1/20:ℝ)^2/4

variable {ι κ : Type*}

theorem Draw.abs_le (R : Draw ι) {i : ι} (hi : i ∈ R.s) :
    |R.z i| ≤ 1/20 := by
  have h : (∑ j ∈ R.s, R.p j) * R.m^2 ≤
      (∑ j ∈ R.s, R.p j) * ((1/20:ℝ)^2/4) + 2*R.m * (∑ j ∈ R.s, R.p j * R.z j) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    linarith only [mul_le_mul_of_nonneg_left (R.width j hj) (R.nn j hj),
      mul_nonneg (R.nn j hj) (sq_nonneg (R.z j))]
  rw [R.mean, R.total] at h
  have hsq : |R.z i|^2 ≤ (1/20:ℝ)^2 := by
    rw [sq_abs]
    linarith only [h, R.width i hi, sq_nonneg (R.z i - 2*R.m)]
  nlinarith only [hsq, abs_nonneg (R.z i)]

/-- The lower weight l may depend arbitrarily on the mark. -/
structure Endpoint (R : Draw ι) (Q : Law κ) where
  w : κ → ι → ℝ
  l : κ → ℝ
  pos : ∀ j ∈ Q.s, 0 < l j
  bounds : ∀ j ∈ Q.s, ∀ i ∈ R.s, l j ≤ w j i ∧ w j i ≤ l j * (1+1/20)

variable {R : Draw ι} {Q : Law κ}

def avg (R : Draw ι) (Q : Law κ) (f : κ → ι → ℝ) :=
  ∑ j ∈ Q.s, Q.p j * ∑ i ∈ R.s, R.p i * f j i

theorem avg_mono {f h : κ → ι → ℝ}
    (hle : ∀ j ∈ Q.s, ∀ i ∈ R.s, f j i ≤ h j i) :
    avg R Q f ≤ avg R Q h := by
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hle j hj i hi) (R.nn i hi)) (Q.nn j hj)

theorem avg_const (R : Draw ι) (Q : Law κ) (c : ℝ) :
    avg R Q (fun _ _ => c) = c := by
  simp only [avg, ← sum_mul, R.total, Q.total, one_mul]

theorem avg_mul (R : Draw ι) (Q : Law κ) (f : κ → ι → ℝ) (c : ℝ) :
    avg R Q (fun j i => f j i * c) = avg R Q f * c := by
  simp only [avg, ← mul_assoc, ← sum_mul]

theorem avg_add (R : Draw ι) (Q : Law κ) (f h : κ → ι → ℝ) :
    avg R Q (fun j i => f j i + h j i) = avg R Q f + avg R Q h := by
  simp only [avg, mul_add, sum_add_distrib]

theorem Endpoint.positive (W : Endpoint R Q) {j : κ} (hj : j ∈ Q.s)
    {i : ι} (hi : i ∈ R.s) : 0 < W.w j i :=
  (W.pos j hj).trans_le (W.bounds j hj i hi).1

theorem Endpoint.avg_pos (W : Endpoint R Q) : 0 < avg R Q W.w := by
  have hh : 0 < ∑ j ∈ Q.s, Q.p j := by rw [Q.total]; norm_num
  have hx : ∃ j ∈ Q.s, 0 < Q.p j := by
    by_contra! h
    exact not_le.mpr hh (sum_nonpos h)
  have hj (j : κ) (hj : j ∈ Q.s) : 0 < ∑ i ∈ R.s, R.p i * W.w j i := by
    have hm : (∑ i ∈ R.s, R.p i) * W.l j ≤ ∑ i ∈ R.s, R.p i * W.w j i := by
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (W.bounds j hj i hi).1 (R.nn i hi)
    rw [R.total, one_mul] at hm
    exact (W.pos j hj).trans_le hm
  obtain ⟨j, hm, hp⟩ := hx
  exact sum_pos' (fun j hj' => mul_nonneg (Q.nn j hj') (hj j hj').le) ⟨j, hm, mul_pos hp (hj j hm)⟩

/-- The weighted bound after averaging over the independent mark. -/
theorem Endpoint.tilt (W : Endpoint R Q) (t : ℝ) :
    avg R Q (fun j i => W.w j i * exp (t * R.z i)) ≤
      avg R Q W.w * exp ((1/20:ℝ)^2 * (t^2+2*|t|) / 8) := by
  unfold avg
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Q.nn j hj)
  simp only [← mul_assoc]
  exact tiltcredit t (by norm_num) (W.pos j hj) R.nn (by rw [R.total]; norm_num)
    R.width R.mean (W.bounds j hj)

/-- Density divided by the common positive normalizing constant.
The parameter r is the exponent penalty. -/
def density (a : Bool) (d y r : ℝ) := exp (g a y d - r)

theorem Endpoint.density_bound (W : Endpoint R Q) {d : ℝ} (hd : 1/10 < d)
    (a : Bool) (y : ℝ) :
    avg R Q (fun j i => W.w j i * density a (d+R.z i) y (damp (star (d+R.z i)) y)) ≤
      avg R Q W.w * density a d y 0 := by
  let t := b a y d
  let E := exp ((1/20:ℝ)^2 * (t^2+2*|t|)/8)
  have he : 0 < E := exp_pos _
  calc
    _ ≤ avg R Q (fun j i => W.w j i * exp (t*R.z i) * (exp (g a y d) / E)) := by
      apply avg_mono
      intro j hj i hi
      have h := damp_point a y (by linarith : 1/20 < d) (R.abs_le hi) (star_le hd (R.abs_le hi))
      unfold density
      rw [mul_assoc, mul_div_assoc', mul_comm (exp (t * R.z i))]
      exact mul_le_mul_of_nonneg_left h (W.positive hj hi).le
    _ = avg R Q (fun j i => W.w j i * exp (t*R.z i)) * (exp (g a y d) / E) := avg_mul _ _ _ _
    _ ≤ (avg R Q W.w * E) * (exp (g a y d) / E) :=
      mul_le_mul_of_nonneg_right (W.tilt t) (by positivity)
    _ = _ := by unfold density; rw [sub_zero]; field_simp

/-- The unscaled parallel sum, with 0/0 interpreted as zero. -/
def harmonic (u v : ℝ) := u*v/(u+v)

theorem harmonic_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : ℝ) :
    harmonic u v ≤ u*(1-t)^2 + v*t^2 := by
  unfold harmonic
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg ((u+v)*t - u)]

theorem harmonic_avg {u v : κ → ι → ℝ} {U V : ℝ}
    (hu : ∀ j ∈ Q.s, ∀ i ∈ R.s, 0 < u j i)
    (hv : ∀ j ∈ Q.s, ∀ i ∈ R.s, 0 < v j i)
    (hU : 0 < U) (hV : 0 < V)
    (h₁ : avg R Q u ≤ U) (h₂ : avg R Q v ≤ V) :
    avg R Q (fun j i => harmonic (u j i) (v j i)) ≤ harmonic U V := by
  let t := U / (U+V)
  calc
    _ ≤ avg R Q (fun j i => u j i * (1-t)^2 + v j i * t^2) :=
      avg_mono fun j hj i hi => harmonic_le (hu j hj i hi) (hv j hj i hi) t
    _ = avg R Q u * (1-t)^2 + avg R Q v * t^2 := by rw [avg_add, avg_mul, avg_mul]
    _ ≤ U * (1-t)^2 + V * t^2 := add_le_add
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
    _ = _ := by unfold harmonic t; field_simp; ring

def binary (a c : Bool) (d x w r y : ℝ) :=
  harmonic (x * density a d y r) (w * density c d (-y) r)

theorem binary_transfer (W V : Endpoint R Q) {d : ℝ} (hd : 1/10 < d)
    (a c : Bool) (y : ℝ) :
    avg R Q (fun j i => binary a c (d+R.z i) (W.w j i) (V.w j i)
      (damp (star (d+R.z i)) y) y) ≤ binary a c d (avg R Q W.w) (avg R Q V.w) 0 y := by
  have h : ∀ D : ℝ, damp (star D) (-y) = damp (star D) y := fun D => by
    simp only [damp, neg_sq]
  have hv := V.density_bound hd c (-y)
  simp only [h] at hv
  exact harmonic_avg (fun _ hj _ hi => mul_pos (W.positive hj hi) (exp_pos _))
    (fun _ hj _ hi => mul_pos (V.positive hj hi) (exp_pos _))
    (mul_pos W.avg_pos (exp_pos _)) (mul_pos V.avg_pos (exp_pos _))
    (W.density_bound hd a y) hv

end
end Tilt

