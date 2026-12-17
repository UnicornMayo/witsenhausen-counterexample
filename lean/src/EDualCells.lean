import EHeatCells
import EEndHeatValid
import AElement

/-! Polynomial inequalities on a compact spacing interval crossed
with a half-line. The observation variable has two rational charts. -/
noncomputable section
namespace AppendixE.Dual
open Real HalfPlane End.Heat
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800

def bern (x y : ℝ) : Sign.Grid → ℝ
  | [] => 0
  | a::t => (1-x)^t.length*Sign.read y a + x*bern x y t

def good (s : Sign.Z) := test 0 1 1 s && test 1 1 0 s
def small (s : Sign.Z) := test 0 1 1 s && test 1 0 0 s

theorem nn {y : ℝ} {s : Sign.Z} (hy : 0 ≤ y)
    (h : good s = true ∨ (small s = true ∧ y ≤ 1)) : 0 ≤ Sign.read y s := by
  simp only [good,small,Bool.and_eq_true] at h
  rcases lt_or_ge y 1 with ht|ht
  · have hv : test 0 1 1 s = true := h.elim And.left (fun a => a.1.1)
    have hp : 0 < 1-y := by linarith
    exact on_cell hv (div_nonneg hy hp.le) (by decide) (by push_cast;field_simp;ring)
  rcases h with h|h
  · exact on_cell h.2 (sub_nonneg.mpr ht) (by decide) (by push_cast;ring)
  exact on_cell h.1.2 (show (0:ℝ) ≤ 0 by norm_num) (by decide) (by push_cast;linarith [h.2])

theorem positivity {x y : ℝ} {s : Sign.Grid} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hy : 0 ≤ y) (h : s.all good = true ∨ (s.all small = true ∧ y ≤ 1)) :
    0 ≤ bern x y s := by
  induction s with
  | nil => simp [bern]
  | cons a t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ha := nn (s:=a) hy (by tauto)
    have ht := ih (by tauto)
    exact add_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) _) ha) (mul_nonneg hx ht)

def Region (a b : ℝ) (f : ℝ → ℝ → ℝ) (band : Bool) :=
  ∀ d y, a ≤ d → d ≤ b → 0 ≤ y → (band = true → y ≤ 1) → 0 ≤ f d y

theorem certify {a b : ℝ} {f : ℝ → ℝ → ℝ} {band : Bool} (s : Sign.Grid) (u M : ℝ)
    (hab : a < b) (hu : 0 < u) (hM : 0 < M)
    (ht : if band then u=1 ∧ s.all small = true else s.all good = true)
    (he : ∀ x y : ℝ, bern x y s = M*f (a+(b-a)*x) (u*y)) : Region a b f band := by
  intro d y hl hh hy h
  have hv := sub_pos.mpr hab
  have hx := div_nonneg (sub_nonneg.mpr hl) hv.le
  have hb : (d-a)/(b-a) ≤ 1 := (div_le_one hv).mpr (by linarith)
  have hw := positivity (s:=s) hx hb (div_nonneg hy hu.le) (by
    split at ht
    · rename_i ht'
      exact .inr ⟨ht.2,by rw [ht.1,div_one];exact h ht'⟩
    exact .inl ht)
  rw [he,mul_div_cancel₀ _ hv.ne',mul_div_cancel₀ _ hu.ne',add_sub_cancel] at hw
  exact nonneg_of_mul_nonneg_right hw hM

structure Params where
  a : ℝ
  b : ℝ
  l : ℝ
  U : ℝ
  V : ℝ
  v : ℝ
  t : ℝ
  A : ℝ
  C : ℝ
  τ : ℝ

namespace Params
variable (p : Params)
def upper (d : ℝ) := p.v+p.t*(d-p.a)
def poly (d x : ℝ) := p.U*p₂ d x + p.V*p₃ d x
def price (d : ℝ) := p.l*(d/p.a)^3
def main (d x : ℝ) := p.price d*(d-x)-p.poly d x
def f₀ (d y : ℝ) := p.main d (-y)+p.A*(-y-d)+2*(-y)^3*(-y-0.9*d)-6*y^2
def f₁ (d y : ℝ) :=
  let x := y*(p.upper d-p.τ)
  p.main d x+p.A*(x-d)
def f₂ (d y : ℝ) :=
  let x := p.upper d-y*p.τ
  p.main d x+p.A*(x-d*d*y*p.τ/2)
def f₃ (d y : ℝ) :=
  let x := p.upper d+y
  let u := d*y + (d*y)^2/2
  (p.main d x-3*p.C*y^2+(p.A+p.C*y^3)*x)*(2+u)+d*u*(p.A+p.C*y^3)
structure Tested : Prop where
  neg : Region p.a p.b p.f₀ false
  left : Region p.a p.b p.f₁ true
  right : Region p.a p.b p.f₂ true
  pos : Region p.a p.b p.f₃ false
end Params
#print axioms certify
end AppendixE.Dual
