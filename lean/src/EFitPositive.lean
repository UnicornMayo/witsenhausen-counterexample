import EFitMean

/-! Positive leading coefficient plus a checked reciprocal residual.
The scalar f under approximation need not itself be continuous. The
polynomial witness has a fixed sign across the entire square. -/
noncomputable section
namespace AppendixE.Fit.Ball
open Real Set Sign
set_option maxHeartbeats 2400000
set_option maxRecDepth 7800

theorem propagate {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ x ∈ unit, f x ≠ 0)
    {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) (hp : 0 < f x) : 0 < f y := by
  by_contra! hh
  have hm : (0:ℝ) ∈ uIcc (f x) (f y) := by
    rw [uIcc_of_ge (hh.trans hp.le)]
    exact ⟨hh,hp.le⟩
  obtain ⟨u,hu,hv⟩ := intermediate_value_uIcc (a:=x) (b:=y) hf.continuousOn hm
  have hu' : u ∈ unit := ⟨(le_min hx.1 hy.1).trans hu.1,hu.2.trans (max_le hx.2 hy.2)⟩
  exact hz u hu' hv

abbrev Scalar := ℝ → ℝ → ℝ
def Square (p : ℝ → ℝ → Prop) := ∀ x ∈ unit, ∀ y ∈ unit, p x y
def Positive (p : Scalar) := Square fun x y => 0 < p x y
def Reciprocal (p q : Scalar) (r : ℝ) := Square fun x y => Close 1 (p x y * q x y) r

variable {a b : Grid} {D E r t : ℝ} {f p q : Scalar}

theorem sign_of_point (hc : ∃ x ∈ unit, ∃ y ∈ unit, 0 < p x y)
    (hn : Square fun x y => p x y ≠ 0)
    (hx : ∀ y, Continuous (fun x => p x y)) (hy : ∀ x, Continuous (p x)) :
    Positive p := by
  obtain ⟨u,hu,v,hv,h⟩ := hc
  intro x h₁ y h₂
  have hb := propagate (hx v) (fun z hz => hn z hz v hv) hu h₁ h
  exact propagate (hy x) (hn x h₁) hv h₂ hb

theorem fixed_sign (hc : 0 < head a) (hD : 0 < D)
    (hn : Square fun x y => value a D x y ≠ 0) : Positive (value a D) := by
  apply sign_of_point (positive_point hc hD) hn
  · intro y;exact (first_cont _ _ _).div_const _
  intro x;exact (second_cont _ _ _).div_const _

theorem residual_sign (hc : 0 < head a) (hD : 0 < D)
    (hr : r < 1) (hm : Reciprocal (value a D) q r) :
    Positive (value a D) ∧ Positive q := by
  have hp : Positive (value a D) :=
    fixed_sign hc hD fun x hx y hy => left_ne_zero_of_mul ((hm x hx y hy).residual hr).ne'
  exact ⟨hp,fun x hx y hy => pos_of_mul_pos_right ((hm x hx y hy).residual hr) (hp x hx y hy).le⟩

theorem slack (hc : 0 < head a) (hD : 0 < D) (hE : 0 < E) (hr : r < 1)
    (hm : Reciprocal (value a D) (value b E) r) (hf : Reciprocal f (value b E) r) :
    Square fun x y => (1-r)/size b E ≤ f x y := by
  have hq := (residual_sign hc hD hr hm).2
  exact fun x hx y hy => (hf x hx y hy).positive hr (hq x hx y hy) (norm hE b x y)

theorem inverse_sign (hc : 0 < head a) (hD : 0 < D)
    (hr : r < 1) (hm : Reciprocal (value a D) q r)
    (ht : Square fun x y => |q x y| ≤ t) :
    Square fun x y => 1/(t+r*t/(1-r)) ≤ value a D x y := by
  have hp := (residual_sign hc hD hr hm).1
  intro x hx y hy
  have hv := ((hm x hx y hy).inv hr (ht x hx y hy)).bound (ht x hx y hy)
  have hw := hp x hx y hy
  rw [abs_of_pos (inv_pos.mpr hw)] at hv
  rw [one_div,inv_le_comm₀ ((inv_pos.mpr hw).trans_le hv) hw]
  exact hv

theorem sqrt_via_inverse (hc : 0 < head a) (hD : 0 < D)
    (hr : r < 1) (hm : Reciprocal (value a D) q r)
    (ht : Square fun x y => |q x y| ≤ t)
    {s : ℝ} (hf : Square fun x y => Close (f x y) ((value a D x y)^2) s)
    (hs : s < (1/(t+r*t/(1-r)))^2) :
    let m := 1/(t+r*t/(1-r))
    Square fun x y => Close (√(f x y)) (value a D x y) (s/(m+√(m^2-s))) := by
  intro m x hx y hy
  have hp := (residual_sign hc hD hr hm).1 x hx y hy
  have hv := ((hm x hx y hy).inv hr (ht x hx y hy)).bound (ht x hx y hy)
  have ha : 0 < m := one_div_pos.mpr ((abs_pos.mpr (inv_ne_zero hp.ne')).trans_le hv)
  exact (hf x hx y hy).sqrt ha (inverse_sign hc hD hr hm ht x hx y hy) hs

#print axioms slack
#print axioms sqrt_via_inverse
end AppendixE.Fit.Ball
