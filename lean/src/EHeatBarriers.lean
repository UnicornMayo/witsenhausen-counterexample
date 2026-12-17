import EHeatPlane

/-! A one-sided polynomial barrier for the sign of the two heat
coefficients. Two scalar ranges of the score suffice. -/
noncomputable section
namespace AppendixE.Barrier
open Real AppendixA End.Heat HalfPlane
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

variable {x y d a : ℝ} {s : Sign.Z}
def low (s : Sign.Z) := test 0 5 1 s && test 5 9 1 s
def high (s : Sign.Z) := test 0 1 1 s && test 1 2 1 s && test 2 3 1 s &&
    test 3 4 1 s && test 4 1 0 s

theorem interval {i j : ℤ} (h : test i j 1 s = true)
    (hl : i ≤ y) (hu : y < j) : 0 ≤ Sign.read y s := by
  have hp := sub_pos.mpr hu
  refine on_cell h (div_nonneg (sub_nonneg.mpr hl) hp.le) (by decide) ?_
  push_cast
  field_simp
  ring

theorem low_nn (hl : 0 ≤ y) (hu : y < 9) (h : low s = true) : 0 ≤ Sign.read y s := by
  simp only [low,Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  rcases lt_or_ge y 5 with h5|h5
  · exact interval h1 (by simpa) (by simpa)
  exact interval h2 (by push_cast;exact h5) (by push_cast;exact hu)

theorem high_nn (hl : 0 ≤ y) (h : high s = true) : 0 ≤ Sign.read y s := by
  simp only [high,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  rcases lt_or_ge y 1 with ha|ha
  · exact interval h1 (by simpa) (by simpa)
  rcases lt_or_ge y 2 with hb|hb
  · exact interval h2 (by push_cast;exact ha) (by push_cast;exact hb)
  rcases lt_or_ge y 3 with hc|hc
  · exact interval h3 (by push_cast;exact hb) (by push_cast;exact hc)
  rcases lt_or_ge y 4 with hd|hd
  · exact interval h4 (by push_cast;exact hc) (by push_cast;exact hd)
  exact on_cell h5 (sub_nonneg.mpr hd) (by decide) (by push_cast;ring)

structure Four where
  r : Sign.Z
  s : Sign.Z
  t : Sign.Z
  u : Sign.Z

def Four.check (q : Four) (f : Sign.Z → Bool) := f q.r && f q.s && f q.t && f q.u

def Four.eval (q : Four) (d y : ℝ) :=
  Sign.read y q.r*(8.26-d)^3 + Sign.read y q.s*(8.26-d)^2*(d-5.8) +
  Sign.read y q.t*(8.26-d)*(d-5.8)^2 + Sign.read y q.u*(d-5.8)^3

theorem Four.valid {q : Four} {f : Sign.Z → Bool} (hl : 5.8 ≤ d) (hu : d ≤ 8.26)
    (ht : q.check f = true) (hn : ∀ {s}, f s = true → 0 ≤ Sign.read y s) : 0 ≤ q.eval d y := by
  simp only [Four.check,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := ht
  have ha := hn h1
  have hb := hn h2
  have hc := hn h3
  have hd := hn h4
  have he := sub_nonneg.mpr hl
  have hg := sub_nonneg.mpr hu
  unfold eval
  positivity

def u (x : ℝ) := 5.8*x
def j (x : ℝ) := 1+u x+(u x)^2/2+(u x)^3/6
def residual (P : ℝ → ℝ → ℝ) (A B C d x : ℝ) :=
  P d x - Q' A B C x + (x-2.65)*Q A B C x
def early (P : ℝ → ℝ → ℝ) (A B C d y : ℝ) :=
  residual P A B C d (y/20) + (2.9+12*(y/20-0.45))*Q A B C (y/20)
def late (P : ℝ → ℝ → ℝ) (A B C d y : ℝ) :=
  residual P A B C d (y+0.45)*(1+j y) + d*Q A B C (y+0.45)*j y
def Early (P : ℝ → ℝ → ℝ) (A B C : ℝ) := ∀ d y, 5.8 ≤ d → d ≤ 8.26 →
    0 ≤ y → y < 9 → 0 ≤ early P A B C d y
def Late (P : ℝ → ℝ → ℝ) (A B C : ℝ) := ∀ d y, 5.8 ≤ d → d ≤ 8.26 →
    0 ≤ y → 0 ≤ late P A B C d y

theorem early_of {P : ℝ → ℝ → ℝ} {A B C : ℝ} (q : Four) (M : ℝ)
    (hM : 0 < M) (ht : q.check low = true)
    (he : ∀ d y : ℝ, q.eval d y = M*early P A B C d y) : Early P A B C := by
  intro d y hl hu h1 h2
  have hv := Four.valid hl hu ht (low_nn h1 h2)
  rw [he] at hv
  exact nonneg_of_mul_nonneg_right hv hM

theorem late_of {P : ℝ → ℝ → ℝ} {A B C : ℝ} (q : Four) (M : ℝ)
    (hM : 0 < M) (ht : q.check high = true)
    (he : ∀ d y : ℝ, q.eval d y = M*late P A B C d y) : Late P A B C := by
  intro d y hl hu h1
  have hv := Four.valid hl hu ht (high_nn h1)
  rw [he] at hv
  exact nonneg_of_mul_nonneg_right hv hM

def L2 (d x : ℝ) := p₂ d (2.65-x)
def R2 (d x : ℝ) := p₂ d (d-2.65+x)
def L3 (d x : ℝ) := p₃ d (2.65-x)
def R3 (d x : ℝ) := p₃ d (d-2.65+x)
end AppendixE.Barrier
