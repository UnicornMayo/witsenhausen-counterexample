import ELaneCheck
import EBitCandidate

/-! Automatic packed arithmetic. The represented quantity is real.
Only the intermediate rounded approximation may be complex. -/
noncomputable section
namespace AppendixE.Lane
open Pack Bit Complex Finset
set_option maxHeartbeats 2600000

structure Format where
  w : ℕ
  m : ℕ
  n : ℕ
  k : ℕ

structure Ball where
  u : ℤ
  r : ℤ

def Format.D (F : Format) : ℤ := 2^F.k
def Format.size (F : Format) (a : Ball) : ℤ := norm F.w F.m F.n a.u
def Format.full (F : Format) (a : Ball) : ℤ := F.size a + a.r

def Format.Holds (F : Format) (x y : ℝ) (a : Ball) (s : ℝ) : Prop :=
  ∃ p : ℕ → ℤ, Support F.m F.n p ∧ mass (L F.m F.n) p < cap F.w ∧
    spack (F.w+1) (L F.m F.n) p = a.u ∧
      ‖(s:ℂ)*F.D - val F.m F.n x y p‖ ≤ (a.r:ℝ)

def Format.product (F : Format) (a b : Ball) :=
  candidate F.w F.m F.n F.k (a.u*b.u)

def Format.error (F : Format) (a b : Ball) :=
  rest F.w F.m F.n F.D a.u b.u (F.product a b)

def Format.mul (F : Format) (a b : Ball) : Ball :=
  ⟨F.product a b, -((-(a.r * F.full b + F.size a * b.r + F.error a b)) / F.D)⟩

def Format.safe (F : Format) (a b : Ball) : Prop :=
  F.k ≤ F.w ∧
  F.size a*F.size b + ↑(length₂ F.m F.n) < cap F.w ∧
  F.size a*F.size b + F.D * norm F.w F.m F.n (F.product a b) < cap F.w

instance (F : Format) (a b : Ball) : Decidable (F.safe a b) := by unfold Format.safe; infer_instance

variable {F : Format} {x y s t : ℝ} {a b : Ball}

theorem Format.dpos (F : Format) : 0<F.D := by unfold D;positivity

theorem Format.Holds.radius (h : F.Holds x y a s) : 0 ≤ a.r := by
  obtain ⟨_,_,_,_,hh⟩ := h
  exact_mod_cast (norm_nonneg _).trans hh

theorem Format.Holds.bound (h : F.Holds x y a s) :
    ‖(s:ℂ)*F.D‖ ≤ (F.full a:ℝ) := by
  obtain ⟨p,_,hp,hu,hh⟩ := h
  have ht := norm_bound hp hu x y
  unfold Format.full
  rw [Int.cast_add,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hh ht)

theorem ceil_le (d v : ℤ) (hd : 0<d) : v ≤ d*(-((-v)/d)) := by
  have hh := Int.emod_nonneg (-v) hd.ne'
  have he := Int.emod_add_mul_ediv (-v) d
  rw [mul_neg]
  omega

theorem times {α β p q v : ℂ} {r s m t n : ℝ} {d h : ℤ}
    (hd : 0<d) (ha : ‖α*d-p‖ ≤ r) (hb : ‖β*d-q‖ ≤ s)
    (hp : ‖p‖ ≤ m) (hq : ‖β*d‖ ≤ n) (ht : ‖p*q-d*v‖ ≤ t)
    (hr : r*n+m*s+t ≤ (d:ℝ)*h) :
    ‖α*β*d-v‖ ≤ (h:ℝ) := by
  have hh : 0<(d:ℝ) := by exact_mod_cast hd
  rw [←mul_le_mul_iff_right₀ hh]
  calc
    _ = ‖(d:ℂ)*(α*β*d-v)‖ := by
      rw [norm_mul,Complex.norm_intCast,abs_of_pos hh]
    _ = ‖(α*d-p)*(β*d)+p*(β*d-q)+(p*q-d*v)‖ := by congr 1;ring
    _ ≤ ‖(α*d-p)*(β*d)‖ + ‖p*(β*d-q)‖ + ‖p*q-d*v‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_mul (α*d-p) (β*d),norm_mul p (β*d-q)]
      exact le_trans (add_le_add (add_le_add
        (mul_le_mul ha hq (norm_nonneg _) ((norm_nonneg _).trans ha))
        (mul_le_mul hp hb (norm_nonneg _) ((norm_nonneg _).trans hp))) ht) hr

theorem Format.Holds.mul (ha : F.Holds x y a s) (hb : F.Holds x y b t)
    (hs : F.safe a b) : F.Holds x y (F.mul a b) (s*t) := by
  have hn := hb.bound
  obtain ⟨p,hp,hm,hu,hα⟩ := ha
  obtain ⟨q,hq,hj,hv,hβ⟩ := hb
  have hm' : mass (L F.m F.n) p = F.size a := mass_eq hm hu
  have hj' : mass (L F.m F.n) q = F.size b := mass_eq hj hv
  have hr := (rep_digits (F.w+1) (L F.m F.n) p).product (rep_digits (F.w+1) (L F.m F.n) q)
  rw [hu,hv,hm',hj'] at hr
  obtain ⟨r,he,hl,hg⟩ := exists_candidate (m:=F.m) (n:=F.n) hr hs.2.1 hs.1
  have hh : mass (L F.m F.n) r < cap F.w := hl.trans_lt hs.2.1
  have ht : spack (F.w+1) (L F.m F.n) r = F.product a b := he
  have hc := mass_eq hh ht
  have hkey := product_bound hp hq (show Support F.m F.n r from hg) hu hv ht
    (d:=F.D) (by rw [hm',hj',hc,abs_of_pos F.dpos];exact hs.2.2) x y
  refine ⟨r,hg,hh,he,?_⟩
  rw [Complex.ofReal_mul]
  apply times F.dpos hα hβ (norm_bound hm hu x y) hn hkey
  have hw := ceil_le F.D (a.r * F.full b + F.size a * b.r + F.error a b) F.dpos
  change a.r * (F.full b:ℝ)+(F.size a:ℝ)*b.r+(F.error a b:ℝ) ≤ (F.D:ℝ)*((F.mul a b).r:ℝ)
  exact_mod_cast hw

#print axioms Format.Holds.mul
end AppendixE.Lane
