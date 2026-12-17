import EExact
import EBand

/-! A small quartic residual verifies the reference spacing without a
numerical solver. The comparison is on the unique positive branch. -/
noncomputable section
namespace AppendixE.Exact
open Sign Cheb Ref Set
set_option maxHeartbeats 2100000

def sq (p : Q) := p*p
def cube (p : Q) := p*p*p
@[simp] theorem at_sq (x : ℝ) (p : Q) : atX x (sq p) = (atX x p)^2 := by simp [sq,pow_two]
@[simp] theorem at_cube (x : ℝ) (p : Q) : atX x (cube p) = (atX x p)^3 := by simp [cube,pow_succ]
def site : Face → Q
  | .inner => rat 15 8 * (X-rat 1)
  | _ => rat 17 2 * (X+rat 1)
def width : Face → Q
  | .inner => rat 123 100
  | _ => rat 123 100 - rat 3 1190 * site .outer * (site .outer - rat 10)
def u (f : Face) := rat 1 17 * site f
def base (f : Face) := rat 15 1000000 * (rat 1 - sq (sq (u f)))
def coeff (f : Face) := rat 68 1000 + rat 26 1000 * cube (rat 1 - sq (u f))
def S : ℕ := 2^90
def root (f : Face) (t : Z) := rat 826 100 + width f * (ofCheb t S - rat 1)
def rad (z : Q) := rat 1 + sq ((z+rat 34 5)*rat 5 106)
def residual (z p : Q) :=
  let a := rad z
  let b := rad (rat 0-z-p)
  sq (sq (p-rat 4488 1000)-a-b) - rat 4*a*b

variable {f : Face} {e : Edge} {z d : ℝ}

theorem site_eq (f : Face) (z : ℝ) : atX (f.X z) (site f) = z := by
  cases f <;> simp only [site,at_times,at_plus,at_minus,at_rat,at_X,Face.X,Face.hi,Face.lo] <;>
    push_cast <;> ring

theorem width_eq (h : f.Valid e) : atX (f.X e.z) (width f) = e.width := by
  unfold Edge.width Edge.floor
  cases f with
  | inner =>
    rw [max_eq_right (show e.z ≤ 0 from h.2)]
    simp only [width,at_rat]
    norm_num
  | outer =>
    rw [max_eq_left (show 0 ≤ e.z from h.1)]
    simp only [width,at_times,at_minus,at_rat,site_eq]
    push_cast
    ring
  | terminal =>
    rw [max_eq_left (show 0 ≤ e.z from h.1)]
    change atX (Face.outer.X e.z) (width .outer) = _
    simp only [width,at_times,at_minus,at_rat,site_eq]
    push_cast
    ring

theorem base_eq (f : Face) (z : ℝ) : atX (f.X z) (base f) = sigma z := by
  simp only [base,u,at_times,at_minus,at_rat,at_sq,site_eq,sigma];push_cast;ring

theorem coeff_eq (f : Face) (z : ℝ) : atX (f.X z) (coeff f) = mu z := by
  simp only [coeff,u,at_times,at_minus,at_plus,at_rat,at_sq,at_cube,site_eq,mu];push_cast;ring

def gap (z : ℝ) := Ref.f ((z+6.8)*5/106)
def quartic (z d : ℝ) := ((d-4.488)^2-(gap z)^2-(gap (-z-d))^2)^2 -
  4*(gap z)^2*(gap (-z-d))^2

theorem rad_eq (p : Q) (x : ℝ) : atX x (rad p) = (gap (atX x p))^2 := by
  simp only [rad,at_plus,at_times,at_rat,at_sq,gap,fsq]
  push_cast
  ring

theorem quartic_eq (p : Q) (f : Face) (z : ℝ) :
    atX (f.X z) (residual (site f) p) = quartic z (atX (f.X z) p) := by
  simp only [residual,at_sq,at_times,at_minus,rad_eq,at_rat,site_eq,quartic]
  norm_num

theorem gap_box {y : ℝ} (h : |y+6.8| ≤ 24) : gap y ∈ Icc (1:ℝ) 1.6 := by
  have hp : 0 < gap y := fpos _
  have he : gap y ^2 = 1+((y+6.8)*5/106)^2 := fsq _
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at ht
  exact ⟨by nlinarith only [hp,he,sq_nonneg ((y+6.8)*5/106)],by nlinarith only [hp,he,ht]⟩

theorem solve_root (hz : z ∈ Icc (-3.75) 17) (hd : d ∈ Icc (6.1:ℝ) 8.26)
    (he : |quartic z d| ≤ 1/10^14) : |d-delta z| ≤ 2/10^14 := by
  have hm := gap_box (y:=z) (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have hn := gap_box (y:=-z-d)
    (abs_le.mpr ⟨by linarith [hz.2,hd.2],by linarith [hz.1,hd.1]⟩)
  have hy : (gap z-gap (-z-d))^2 ≤ 0.6^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _)
      (show |gap z-gap (-z-d)| ≤ 0.6 by
        exact abs_le.mpr ⟨by linarith [hm.1,hn.2],by linarith [hm.2,hn.1]⟩) 2
    rwa [sq_abs] at hh
  let a := d-4.488+gap z+gap (-z-d)
  let b := (d-4.488)^2-(gap z-gap (-z-d))^2
  have ha : 1 ≤ a := by unfold a;linarith [hd.1,hm.1,hn.1]
  have hb : 1 ≤ b := by unfold b;nlinarith only [hy,hd.1]
  have hr : quartic z d = (d-fixed z d)*(a*b) := by
    change _ = (d-(2.244+gap z+(2.244+gap (-z-d))))*_
    unfold quartic a b
    ring
  rw [hr,abs_mul] at he
  have ht := (le_mul_of_one_le_right (abs_nonneg (d-fixed z d))
    ((one_le_mul_of_one_le_of_one_le ha hb).trans (le_abs_self _))).trans he
  have hs : |fixed z d - delta z| ≤ |d-delta z| *5/106 := by
    nth_rw 1 [delta_eq z]
    rw [fixed,fixed,add_sub_add_left_eq_sub]
    have hh := Rlip (-z-d) (-z-delta z)
    rwa [show -z-d-(-z-delta z) = -(d-delta z) by ring,abs_neg] at hh
  linarith only [ht,hs,abs_sub_le d (fixed z d) (delta z)]

#print axioms solve_root
end AppendixE.Exact
