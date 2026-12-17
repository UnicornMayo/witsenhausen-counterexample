import LatticeSum
import TiltFinite
import Rays

/- The symmetric mesh price of Appendix C is a lower bound for the continuous
   damped credit. The hypotheses on the input samples need only be one-sided.
   The normalizing constant omitted in Tilt.binary is restored here. -/

noncomputable section
namespace AppendixC
open Real Tilt MeasureTheory

def mask (a : Bool) : ℝ := if a then exp 5 else 0

def factor (d x : ℝ) : ℝ := exp (damp (Tilt.star d) 0 + (d/2)^2/2) / (x*d^2)

def beta : ℝ := 1/2 + 11/12800

def pair (a c : Bool) {d x w : ℝ} (hd : 0 < d) (hl : d ≤ 8) (hx : 0 < x) (hw : 0 < w) :
    Kernel Bool where
  β := beta
  w := fun i => if i then factor d x else factor d w
  a := fun i => if i then d/2 else -(d/2)
  c := fun i => if i then mask a else mask c
  βlo := by norm_num [beta]
  βhi := by norm_num [beta]
  wpos := by intro i; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte, factor] <;> positivity
  ale := by intro i; cases i <;> simp [abs_of_pos (half_pos hd)] <;> linarith
  clo := by intro i; cases i <;> simp [mask] <;> split <;> positivity
  chi := by intro i; cases i <;> simp [mask] <;> split <;> first | exact le_rfl | exact (exp_pos _).le

def side (a : Bool) (d x y : ℝ) := factor d x * exp (d/2*y) *
    (1 + mask a * exp (-(y+d/2)^2))

private lemma side_mul (a : Bool) {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (y : ℝ) :
    side a d x y * (x * density a d y (damp (Tilt.star d) y)) = exp (-beta*y^2) := by
  have hm : mask a * exp (-(y+d/2)^2) = extra a (d/2+y) := by
    cases a <;> simp [mask, extra, sub_eq_add_neg, exp_add, add_comm y]
  have hp : 0 < 1+extra a (d/2+y) := by linarith [extra_nonneg a (d/2+y)]
  unfold side factor density
  rw [hm, exp_sub, exp_g a y hd]
  generalize 1 + extra a (d/2+y) = t at hp ⊢
  field_simp
  rw [← exp_add, ← exp_add, ← exp_add]
  congr 1
  unfold damp beta
  ring

lemma pair_eq (a c : Bool) {d x w : ℝ} (hd : 0 < d) (hl : d ≤ 8) (hx : 0 < x) (hw : 0 < w)
    (y : ℝ) :
    (pair a c hd hl hx hw).value y = binary a c d x w (damp (Tilt.star d) y) y := by
  have hs : (pair a c hd hl hx hw).den y = side a d x y + side c d w (-y) := by
    simp [Kernel.den, pair, side, show (-y+d/2)^2=(y+ -(d/2))^2 by ring]
  have hm := side_mul a hd hx y
  have hn := side_mul c hd hw (-y)
  rw [neg_sq, show damp (Tilt.star d) (-y) = damp (Tilt.star d) y by simp [damp]] at hn
  have he := (pair a c hd hl hx hw).den_pos y
  rw [hs] at he
  have hp : 0 < x * density a d y (damp (Tilt.star d) y) := mul_pos hx (exp_pos _)
  have hq : 0 < w * density c d (-y) (damp (Tilt.star d) y) := mul_pos hw (exp_pos _)
  unfold Kernel.value binary harmonic
  rw [hs, div_eq_div_iff he.ne' (add_pos hp hq).ne']
  change exp (-beta*y^2) * _ = _
  linarith only [congrArg (fun t => t * (w * density c d (-y) (damp (Tilt.star d) y))) hm,
    congrArg (fun t => t * (x * density a d y (damp (Tilt.star d) y))) hn]

theorem binary_lattice (a c : Bool) {d x w : ℝ} (hd : 0 < d) (hl : d ≤ 8)
    (hx : 0 < x) (hw : 0 < w) (J : Finset ℤ) :
    20000 / (20001*12) * ∑ n ∈ J, binary a c d x w (damp (Tilt.star d) (n/12)) (n/12) ≤
      ∫ y, binary a c d x w (damp (Tilt.star d) y) y := by
  simpa only [pair_eq] using (pair a c hd hl hx hw).lattice_mesh J


private theorem harmonic_scale {m U V : ℝ} (hm : 0 < m) (hu : 0 < U) (hv : 0 < V) :
    harmonic (m*U) (m*V) = m * harmonic U V := by
  unfold harmonic
  rw [← mul_add]
  field_simp

private theorem integer_price {u v : ℤ} {U V : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hU : (u:ℝ) ≤ U) (hV : (v:ℝ) ≤ V) : (Rays.price u v:ℝ) ≤ harmonic U V := by
  have heu : 0 < (u:ℝ) := by exact_mod_cast hu
  have hev : 0 < (v:ℝ) := by exact_mod_cast hv
  have hup := heu.trans_le hU
  have hvp := hev.trans_le hV
  have hin : Rays.price u v * (u+v) ≤ u*v := Int.ediv_mul_le _ (add_pos hu hv).ne'
  have hi : (Rays.price u v:ℝ) * (u+v) ≤ (u:ℝ)*v := by exact_mod_cast hin
  have hc : (Rays.price u v:ℝ) ≤ harmonic (u:ℝ) (v:ℝ) := (le_div_iff₀ (by positivity)).mpr hi
  apply hc.trans
  unfold harmonic
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hU (show 0 ≤ (v:ℝ)*V by positivity),
    mul_le_mul_of_nonneg_right hV (show 0 ≤ (u:ℝ)*U by positivity)]

def sample (a : Bool) (S d y : ℝ) : ℝ :=
  S * (20000 / (20001*12)) / √(2*π) * density a d y (damp (Tilt.star d) y)

theorem sample_formula (a : Bool) {d : ℝ} (hd : 0 < d) (S y : ℝ) :
    sample a S d y = (20000*S*d^2)/(20001*12) * exp (-damp (Tilt.star d) y) *
      (exp (-((d/2+y)^2)/2) / √(2*π)) / (1 + mask a * exp (-(d/2+y)^2)) := by
  have hm : mask a * exp (-(d/2+y)^2) = extra a (d/2+y) := by
    cases a <;> simp [mask, extra, sub_eq_add_neg, exp_add]
  unfold sample density
  rw [hm, exp_sub, exp_g a y hd, exp_neg]
  ring


private theorem sample_bound {a : Bool} {S d y : ℝ} (hS : 0 < S) {x u : ℤ} (hx : 0 < x)
    (hu : (u:ℝ) ≤ sample a S d y) :
    ((x*u:ℤ):ℝ) ≤ (S^2 / √(2*π) * (20000 / (20001*12))) *
      ((x:ℝ)/S * density a d y (damp (Tilt.star d) y)) := by
  rw [Int.cast_mul]
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ (x:ℝ) by positivity)).trans
  unfold sample
  exact le_of_eq (by field_simp)

/-- The integer sum computed by the two-ray checker compares to the continuous
damped credit at the actual scaled integer vertex weights. No equality of floors
is needed. In the application J = [-32,32] and S = 2,000,000,000. -/
theorem credit_to_integral (a c : Bool) {S d : ℝ} (hS : 0 < S) (hd : 0 < d) (hl : d ≤ 8)
    {x w : ℤ} (hx : 0 < x) (hw : 0 < w) (J : Finset ℤ) (u v : ℤ → ℤ)
    (hu : ∀ n ∈ J, 0 < u n) (hv : ∀ n ∈ J, 0 < v n)
    (hu' : ∀ n ∈ J, (u n:ℝ) ≤ sample a S d (n/12))
    (hv' : ∀ n ∈ J, (v n:ℝ) ≤ sample c S d (-(n/12))) :
    (Rays.credit J u v x w : ℝ) ≤ S^2 / √(2*π) *
      ∫ y, binary a c d ((x:ℝ)/S) ((w:ℝ)/S) (damp (Tilt.star d) y) y := by
  have hx' : 0 < (x:ℝ)/S := by positivity
  have hw' : 0 < (w:ℝ)/S := by positivity
  have hm : 0 < S^2 / √(2*π) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (binary_lattice a c hd hl hx' hw' J) hm.le)
  unfold Rays.credit
  rw [Int.cast_sum, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have left := sample_bound hS hx (hu' n hn)
  have right := sample_bound hS hw (hv' n hn)
  rw [show damp (Tilt.star d) (-((n:ℝ)/12)) = damp (Tilt.star d) (n/12) by simp [damp]] at right
  have hi := integer_price (mul_pos hx (hu n hn)) (mul_pos hw (hv n hn)) left right
  unfold density at hi
  rw [harmonic_scale (by positivity) (mul_pos hx' (exp_pos _)) (mul_pos hw' (exp_pos _))] at hi
  exact hi

end AppendixC
