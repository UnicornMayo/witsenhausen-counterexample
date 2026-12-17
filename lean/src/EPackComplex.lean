import EPacket
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A phase-valued interpretation avoids imposing any symmetry on
rounded intermediate digits. The initial and final cosine grids are
real, and the algebra controls errors in the complex norm. -/
noncomputable section
namespace AppendixE.Pack
open Finset Bit Complex
set_option maxHeartbeats 2400000

def Cval (a : Eval) (f : ℕ → ℂ) : ℂ :=
  ⟨a (fun i => (f i).re),a (fun i => (f i).im)⟩

variable {n w N B : ℕ} {u m : ℤ} {a : Eval}

theorem Cval.add (a b : Eval) (f : ℕ → ℂ) :
    Cval (fun g => a g+b g) f = Cval a f + Cval b f := rfl

theorem Cval.sub (a b : Eval) (f : ℕ → ℂ) :
    Cval (fun g => a g-b g) f = Cval a f - Cval b f := rfl

theorem Cval.scale (a : Eval) (r : ℤ) (f : ℕ → ℂ) :
    Cval (fun g => r*a g) f = r*Cval a f := by
  apply Complex.ext <;> simp [Cval,mul_re,mul_im]

theorem Cval.lin (n : ℕ) (x : ℕ → ℤ) (f : ℕ → ℂ) :
    Cval (Pack.lin n x) f = ∑ i ∈ range n, (x i:ℂ)*f i := by
  apply Complex.ext <;> simp [Cval,Pack.lin,re_sum,im_sum,mul_re,mul_im]

theorem Rep.cbound (h : Rep (2^w) n u m a) (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖Cval a f‖ ≤ m := by
  obtain ⟨x,_,hm,ha⟩ := h.digits
  rw [←show lin n x=a from funext ha,Cval.lin]
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (Int.cast_le.mpr hm))
  rw [mass,Int.cast_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,Int.cast_abs,Complex.norm_intCast]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

theorem Rep.ccompute (h : Rep (2^(w+1)) n u m a) (hl : m < (2^w:ℤ))
    (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖Cval a f‖ ≤ (normCode w n u:ℝ) := by
  simpa using (h.resum hl).cbound f hf

theorem Cval.mul (n t : ℕ) (x y : ℕ → ℤ) (f : ℕ → ℂ) :
    Cval (fun g => Pack.lin n x (fun i => Pack.lin t y (fun j => g (i+j)))) f =
      ∑ i ∈ range n, (x i:ℂ)*(∑ j ∈ range t, (y j:ℂ)*f (i+j)) := by
  apply Complex.ext <;> simp [Cval,Pack.lin,re_sum,im_sum,mul_re,mul_im]

theorem Rep.shift (h : Rep B n u m a) (k : ℕ) (hk : k<n) :
    Rep B (n+n) (u*(B:ℤ)^k) m (fun f => a (fun i => f (i+k))) := by
  simpa using h.product (Rep.atom (B:=B) 1 hk)

#print axioms Rep.ccompute
#print axioms Rep.shift
end AppendixE.Pack
