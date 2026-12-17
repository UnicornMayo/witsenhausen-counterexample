import EBitDiv
import EHCBridge
import EFitBall

/-! Evaluate a proposed polynomial residual without first rounding the
product. Input, output and approximation error are all included on the
squared scale. -/
namespace AppendixE.Lane
open Bit Pack Sign

def Format.res (F : Format) (a b c : Ball) : ℤ :=
  a.r*F.full b + F.size a*b.r +
  rest F.w F.m F.n F.D a.u b.u c.u + F.D*c.r

def Format.resOK (F : Format) (a b c : Ball) : Prop :=
  F.size a*F.size b + F.D*F.size c < cap F.w

instance (F : Format) (a b c : Ball) : Decidable (F.resOK a b c) := by
  unfold Format.resOK; infer_instance

def Format.one (F : Format) : Ball := F.constant F.D 0

def Format.unitOK (F : Format) (a b : Ball) : Prop :=
  F.D < cap F.w ∧ F.resOK a b F.one ∧ F.res a b F.one < F.D^2

instance (F : Format) (a b : Ball) : Decidable (F.unitOK a b) := by
  unfold Format.unitOK; infer_instance

noncomputable section
open Fit.Ball (Close)
set_option maxHeartbeats 2400000

variable {F : Format} {a b c : Ball} {x y s t u : ℝ}

theorem Format.Holds.one (h : F.D < cap F.w) : F.Holds x y F.one 1 := by
  exact Format.Holds.constant (by rw [abs_of_pos F.dpos];exact h) (by simp)

theorem Format.Holds.res (ha : F.Holds x y a s) (hb : F.Holds x y b t)
    (hc : F.Holds x y c u) (hs : F.resOK a b c) :
    Close (s*t) u ((F.res a b c:ℝ)/(F.D:ℝ)^2) := by
  have hd : (0:ℝ) < F.D := by exact_mod_cast F.dpos
  have ht := hb.bound
  obtain ⟨p,hp,mp,up,h₁⟩ := ha
  obtain ⟨q,hq,mq,uq,h₂⟩ := hb
  obtain ⟨r,hr,mr,ur,h₃⟩ := hc
  have hp' := norm_bound mp up x y
  have hw := product_bound hp hq hr up uq ur (d:=F.D)
    (by rw [mass_eq mp up,mass_eq mq uq,mass_eq mr ur,abs_of_pos F.dpos];exact hs) x y
  let P := val F.m F.n x y p
  let Q := val F.m F.n x y q
  let R := val F.m F.n x y r
  let D := (F.D:ℂ)
  have hD : ‖D‖=(F.D:ℝ) := by rw [show D=(F.D:ℂ) from rfl,Complex.norm_intCast,abs_of_pos hd]
  rw [Close,le_div_iff₀ (by positivity)]
  calc
    _ = ‖↑(s*t-u:ℝ)*D^2‖ := by rw [norm_mul,norm_pow,hD,Complex.norm_real,Real.norm_eq_abs]
    _ = ‖((s:ℂ)*D-P)*((t:ℂ)*D) + P*((t:ℂ)*D-Q) + (P*Q-D*R) + D*(R-(u:ℂ)*D)‖ := by
      congr 1
      push_cast
      ring
    _ ≤ ‖((s:ℂ)*D-P)*((t:ℂ)*D)‖ + ‖P*((t:ℂ)*D-Q)‖ + ‖P*Q-D*R‖ + ‖D*(R-(u:ℂ)*D)‖ :=
      (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ _ := by
      rw [norm_mul _ ((t:ℂ)*D),norm_mul P,norm_mul D,norm_sub_rev R,hD]
      unfold Format.res
      push_cast
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul h₁ ht (norm_nonneg _) ((norm_nonneg _).trans h₁))
        (mul_le_mul hp' h₂ (norm_nonneg _) ((norm_nonneg _).trans hp'))) hw)
        (mul_le_mul_of_nonneg_left h₃ hd.le)

theorem Format.Holds.unit (ha : F.Holds x y a s) (hb : F.Holds x y b t)
    (hs : F.unitOK a b) :
    Close 1 (s*t) ((F.res a b F.one:ℝ)/(F.D:ℝ)^2) :=
  (ha.res hb (Format.Holds.one hs.1) hs.2.1).symm

theorem Format.unitOK.lt_one (h : F.unitOK a b) :
    (F.res a b F.one:ℝ)/(F.D:ℝ)^2 < 1 := by
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  rw [div_lt_one (by positivity)]
  exact_mod_cast h.2.2

theorem Format.Holds.unit_pos (ha : F.Holds x y a s) (hb : F.Holds x y b t)
    (hs : F.unitOK a b) : 0 < s*t :=
  (ha.unit hb hs).residual hs.lt_one

#print axioms Format.Holds.res
#print axioms Format.Holds.unit_pos
end
end AppendixE.Lane
