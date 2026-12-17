import ELane

/-! In the packed model a product requires one integer multiplication
and no witness for the discarded part. The residual is the difference
of two integers, interpreted at the common frequency origin. -/
noncomputable section
namespace AppendixE.Lane
open Pack Bit Complex Finset
set_option maxHeartbeats 2300000

def radix (w : ℕ) : ℤ := (2:ℤ)^(w+1)
def shift (w m n : ℕ) (v : ℤ) : ℤ := v * radix w ^ origin m n
def cap (w : ℕ) : ℤ := (2:ℤ)^w
def length₂ (m n : ℕ) := L m n + L m n
def norm (w m n : ℕ) (v : ℤ) : ℤ := (normCode w (L m n) v:ℤ)
def rest (w m n : ℕ) (d u v t : ℤ) : ℤ :=
  (normCode w (length₂ m n) (u*v-d*shift w m n t):ℤ)

variable {m n w : ℕ} {p q t : ℕ → ℤ} {d u v r : ℤ}

theorem mass_eq (hp : mass (L m n) p < cap w)
    (hu : spack (w+1) (L m n) p = u) :
    mass (L m n) p = norm w m n u := by rw [norm,←hu,norm_eq hp]

theorem norm_bound (hp : mass (L m n) p < cap w)
    (hu : spack (w+1) (L m n) p = u) (x y : ℝ) :
    ‖val m n x y p‖ ≤ (norm w m n u:ℝ) := by
  rw [←mass_eq hp hu]
  exact (rep_digits (w+1) _ p).cbound _ (phase_norm _ _ _ _ _)

theorem product_bound (hp : Support m n p) (hq : Support m n q) (ht : Support m n t)
    (hu : spack (w+1) (L m n) p = u)
    (hv : spack (w+1) (L m n) q = v)
    (hr : spack (w+1) (L m n) t = r)
    (hb : mass (L m n) p * mass (L m n) q + |d| * mass (L m n) t < cap w)
    (x y : ℝ) :
    ‖val m n x y p * val m n x y q - d*val m n x y t‖ ≤ (rest w m n d u v r:ℝ) := by
  have hc := ((rep_digits (w+1) _ p).product (rep_digits (w+1) _ q)).sub
    (((rep_digits (w+1) _ t).shift (origin m n) (origin_lt _ _)).scale d)
  rw [hu,hv,hr,Nat.cast_pow,Nat.cast_ofNat] at hc
  have hh := hc.ccompute hb (phase (W m) (2*m) (2*n) x y) (phase_norm _ _ _ _ _)
  rw [Cval.sub,Cval.scale,product_val hp hq,shift_val ht] at hh
  simpa only [rest,shift,radix,length₂,Int.cast_natCast] using hh

#print axioms norm_bound
#print axioms product_bound
end AppendixE.Lane
