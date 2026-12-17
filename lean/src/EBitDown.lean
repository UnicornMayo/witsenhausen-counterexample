import EBitHints
import ELaneLinear

/-! Division by powers of two at the same scale. The radius includes
the exact absolute mass of the rounding terms, including negative entries. -/
namespace AppendixE.Lane
open Bit Pack Finset

def Format.downOK (F : Format) (k : ℕ) : Prop :=
  k ≤ F.w ∧ (L F.m F.n:ℤ)*(2^k-1) < (2:ℤ)^(F.w+1)-1

instance (F : Format) (k : ℕ) : Decidable (F.downOK k) := by unfold Format.downOK;infer_instance

def Format.down (F : Format) (k : ℕ) (a : Ball) : Ball :=
  ⟨floorCode F.w (L F.m F.n) k a.u,
    -((-(a.r+floorError F.w (L F.m F.n) k a.u))/(2^k:ℤ))⟩

def Format.scalar (F : Format) (c : ℤ) (k : ℕ) (a : Ball) : Ball :=
  F.down k (a.times c)

end AppendixE.Lane

noncomputable section
namespace AppendixE.Lane
open Bit Pack Finset
set_option maxHeartbeats 2000000

variable {F : Format} {a : Ball} {x y s : ℝ} {k m n : ℕ} {p : ℕ → ℤ}

theorem Support.floor (hp : Support m n p) (k : ℕ) :
    Support m n (fun i => p i/(2^k:ℤ)) := by
  intro i hi hn
  exact hp i hi (fun he => hn (by simp only [he,Int.zero_ediv]))

theorem val_floor (m n k : ℕ) (p : ℕ → ℤ) (x y : ℝ) :
    val m n x y p - (2^k:ℂ)*val m n x y (fun i => p i/(2^k:ℤ)) =
      val m n x y (floorRem k p) := by
  rw [val,val,val,Cval.lin,Cval.lin,Cval.lin,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←mul_assoc,←sub_mul,←floorRem_eq]
  push_cast
  rfl

theorem Format.Holds.down (ha : F.Holds x y a s) (hk : F.downOK k) :
    F.Holds x y (F.down k a) (s/2^k) := by
  obtain ⟨p,hp,hm,hu,hv⟩ := ha
  let N := L F.m F.n
  let e := floorRem k p
  let t (i : ℕ) := p i/(2^k:ℤ)
  have hg : mass N e < 2^(F.w+1)-1 := (floorRem_mass _ _ _).trans_lt hk.2
  have he : floorError F.w N k a.u = mass N e := by
    rw [←hu,floorError_eq hm hk.1 hg]
  have ht : floorCode F.w N k a.u = spack (F.w+1) N t := by
    rw [←hu,floorCode_eq hm hk.1]
  refine ⟨t,hp.floor k,(mass_floor _ _ _).trans_lt hm,ht.symm,?_⟩
  have hb : ‖val F.m F.n x y e‖ ≤ (mass N e:ℝ) :=
    (rep_digits (F.w+1) N e).cbound _ (phase_norm _ _ _ _ _)
  have hl : (a.r:ℝ)+(mass N e:ℝ) ≤ (2:ℝ)^k * (F.down k a).r := by
    have hx : a.r+mass N e ≤ (2:ℤ)^k*(F.down k a).r := by
      change a.r+mass N e ≤ (2:ℤ)^k*(-((-(a.r+floorError F.w N k a.u))/(2^k:ℤ)))
      rw [he]
      exact ceil_le _ _ (by positivity)
    exact_mod_cast hx
  rw [←mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^k)]
  calc
    _ = ‖(2:ℂ)^k*((↑(s/2^k:ℝ):ℂ)*F.D-val F.m F.n x y t)‖ := by
      rw [norm_mul,norm_pow,Complex.norm_ofNat]
    _ = ‖((s:ℂ)*F.D-val F.m F.n x y p)+val F.m F.n x y e‖ := by
      congr 1
      unfold e t
      rw [←val_floor]
      push_cast
      field_simp
      ring
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hv hb).trans hl)

theorem Format.Holds.scalar (ha : F.Holds x y a s) (c : ℤ)
    (hk : F.downOK k) (hs : |c| * F.size a < cap F.w) :
    F.Holds x y (F.scalar c k a) ((c:ℝ)/2^k*s) := by
  rw [div_mul_eq_mul_div]
  exact (ha.times c hs).down hk

#print axioms Format.Holds.scalar
#print axioms val_floor
#print axioms Format.Holds.down
end AppendixE.Lane
