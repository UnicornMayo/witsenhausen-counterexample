import EFitDecay

/-! Exponential tilts retain rapid decay for a Gaussian window.
Testing all tilts permits the posterior identity for bounded spreads
as well as polynomials. -/
noncomputable section
namespace AppendixF.Post
open Filter Topology Real AppendixA AppendixE AppendixE.Fit
set_option maxHeartbeats 1600000

def Rapid (w : ℝ → ℝ) := ∀ a : ℝ, Flat (fun x => w x * exp (x*a))
def Multiplier (f : ℝ → ℝ) := ∀ w, Rapid w → Rapid (fun x => w x*f x)

variable {w v f g : ℝ → ℝ}

theorem Rapid.flat (h : Rapid w) : Flat w := by simpa using h 0

theorem Rapid.add (hw : Rapid w) (hv : Rapid v) : Rapid (fun x => w x + v x) := by
  intro a
  simp only [add_mul]
  exact (hw a).add (hv a)

theorem Rapid.scale (hw : Rapid w) (r : ℝ) : Rapid (fun x => r*w x) := by
  intro a
  simp only [mul_assoc]
  exact (hw a).scale r

theorem Rapid.shift (r : ℝ) : Rapid (fun y => phi (y-r)) := by
  intro a
  convert ((flat_exp a).affine r).scale (exp (r*a)) using 1
  ext y
  rw [mul_left_comm,← exp_add,show r*a+(y-r)*a = y*a by ring]

theorem Multiplier.of_mod (h : Fit.Mod f) : Multiplier f := by
  intro u hu a
  simp only [mul_right_comm _ (f _)]
  exact h _ (hu a)

theorem Multiplier.add (hf : Multiplier f) (hg : Multiplier g) :
    Multiplier (fun x => f x + g x) := by
  intro u hu
  simp only [mul_add]
  exact (hf u hu).add (hg u hu)

theorem Multiplier.sub (hf : Multiplier f) (hg : Multiplier g) :
    Multiplier (fun x => f x - g x) := by
  intro u hu
  simp only [mul_sub]
  simpa only [neg_one_mul,sub_eq_add_neg] using (hf u hu).add ((hg u hu).scale (-1))

theorem Multiplier.mul (hf : Multiplier f) (hg : Multiplier g) :
    Multiplier (fun x => f x * g x) := by
  intro u hu
  simp only [← mul_assoc]
  exact hg _ (hf u hu)

theorem Multiplier.pow (hf : Multiplier f) (n : ℕ) : Multiplier (fun x => f x^n) := by
  induction n with
  | zero => simpa using Multiplier.of_mod (Fit.Mod.const 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem Multiplier.tilt (a : ℝ) : Multiplier (fun x => exp (x*a)) := by
  intro u hu c
  simp only [mul_assoc,← exp_add,← mul_add]
  exact hu (a+c)

theorem Multiplier.dominate (hg : Multiplier g) (h : ∀ x, |f x| ≤ g x) : Multiplier f := by
  intro u hu a n
  refine squeeze_zero_norm (a:=fun x => ‖x^n*(u x*g x * exp (x*a))‖) ?_
    (by simpa using (hg u hu a n).norm)
  intro x
  simp only [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((h x).trans (le_abs_self _)) (abs_nonneg _))
    (abs_nonneg _)) (abs_nonneg _)

#print axioms Multiplier.dominate
end AppendixF.Post
