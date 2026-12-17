import EEndJet
import EEndMills

/-! Correctness of second-order fixed-point enclosures. A jet denotes
a quadratic polynomial in the local coordinate, with a certified
uniform remainder. -/
noncomputable section
namespace AppendixE.End.Table
open Real
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

theorem scale_pos : 0 < S := by norm_num [S]
theorem scale_pos' : (0:ℝ) < S := by exact_mod_cast scale_pos

theorem abs_eq (n : ℤ) : (ab n : ℝ) = |(n:ℝ)| := by
  unfold ab
  simp

theorem div_bound (u d : ℤ) (hd : 0 < d) :
    |(u:ℝ) - (↑(u/d):ℝ)*d| ≤ (d:ℝ) := by
  have h₁ := Int.emod_nonneg u hd.ne'
  have h₂ := Int.emod_lt_of_pos u hd
  have h₃ := Int.emod_add_mul_ediv u d
  have h₄ : (0:ℝ) ≤ (u:ℝ) - (↑(u/d):ℝ)*d := by
    exact_mod_cast (show (0:ℤ) ≤ u-(u/d)*d by linarith)
  rw [abs_of_nonneg h₄]
  exact_mod_cast (show u-(u/d)*d ≤ d by linarith)

theorem ceil_bound (u d : ℤ) (hd : 0 < d) :
    (u:ℝ) ≤ ((↑(u/d):ℝ)+1)*d := by
  linarith only [(abs_le.mp (div_bound u d hd)).2]

namespace Jet
def val (j : Jet) (t : ℝ) : ℝ := j.a + j.b*t+j.c*t^2

def Fits (j : Jet) (t x : ℝ) : Prop := |x*S-j.val t| ≤ (j.e:ℝ)
def Good (j : Jet) (t x : ℝ) : Prop := j.ok = true → j.Fits t x

variable {x y t : ℝ} {j k : Jet}

theorem side (v a : ℝ) (ha : |a| ≤ 1) : |v*a| ≤ |v| := by
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left ha (abs_nonneg v)

theorem dev_bound (j : Jet) (ht : |t| ≤ 1) :
    |j.val t-j.a| ≤ (ab j.b:ℝ)+ab j.c := by
  rw [abs_eq,abs_eq,val,show (j.a:ℝ)+j.b*t+j.c*t^2-j.a=j.b*t+j.c*t^2 by ring]
  exact (abs_add_le _ _).trans (add_le_add (side _ _ ht)
    (side _ _ (by rw [abs_pow];simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2)))

theorem val_bound (j : Jet) (ht : |t| ≤ 1) :
    |j.val t| ≤ (ab j.a:ℝ)+ab j.b+ab j.c := by
  have h := dev_bound j ht
  rw [abs_eq]
  linarith only [h,abs_sub_abs_le_abs_sub (j.val t) (j.a:ℝ)]

theorem Fits.dev (h : j.Fits t x) (ht : |t| ≤ 1) :
    |x*S-j.a| ≤ (j.dev:ℝ) := by
  rw [Jet.dev]
  push_cast
  unfold Fits at h
  linarith only [h,dev_bound j ht,abs_sub_le (x*S) (j.val t) (j.a:ℝ)]

theorem Fits.mag (h : j.Fits t x) (ht : |t| ≤ 1) :
    |x*S| ≤ (j.mag:ℝ) := by
  rw [Jet.mag,Int.cast_add,abs_eq]
  linarith only [h.dev ht,abs_sub_abs_le_abs_sub (x*S) (j.a:ℝ)]

theorem Fits.lo (h : j.Fits t x) (ht : |t| ≤ 1) :
    (j.lo:ℝ) ≤ x*S := by rw [Jet.lo,Int.cast_sub];linarith only [(abs_le.mp (h.dev ht)).1]

theorem Fits.hi (h : j.Fits t x) (ht : |t| ≤ 1) :
    x*S ≤ (j.hi:ℝ) := by rw [Jet.hi,Int.cast_add];linarith only [(abs_le.mp (h.dev ht)).2]

theorem Good.add (h : j.Good t x) (g : k.Good t y) : (j.add k).Good t (x+y) := by
  intro hs
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  have hh := abs_add_le (x*S-j.val t) (y*S-k.val t)
  unfold Fits
  rw [show (x+y)*S-(j.add k).val t = (x*S-j.val t)+(y*S-k.val t) by
    simp only [val,Jet.add,Int.cast_add];ring]
  exact (hh.trans (add_le_add (h h₁) (g h₂))).trans_eq (by simp [Jet.add])

theorem Good.sub (h : j.Good t x) (g : k.Good t y) : (j.sub k).Good t (x-y) := by
  intro hs
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  have hh := abs_sub (x*S-j.val t) (y*S-k.val t)
  unfold Fits
  rw [show (x-y)*S-(j.sub k).val t = (x*S-j.val t)-(y*S-k.val t) by
    simp only [val,Jet.sub,Int.cast_sub];ring]
  exact (hh.trans (add_le_add (h h₁) (g h₂))).trans_eq (by simp [Jet.sub])

theorem good_const (a : ℤ) (t : ℝ) : (const a).Good t ((a:ℝ)/S) := by
  intro _
  simp [Fits,val,const,div_mul_cancel₀ _ scale_pos'.ne']

theorem good_unit (a : ℤ) (t : ℝ) : (unit a).Good t (a:ℝ) := by
  intro _
  simp [Fits,val,unit]

theorem good_mid (j : Jet) (t : ℝ) : j.mid.Good t (j.val t/S) := by
  intro _
  rw [Fits,div_mul_cancel₀ _ scale_pos'.ne']
  simp [val,mid]

theorem grow_good (h : j.Good t x) {e : ℤ} {b : Bool}
    (he : b = true → j.ok = true → |(y-x)*S| ≤ (e:ℝ)) : (j.grow e b).Good t y := by
  intro hs
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  simp only [Fits, grow, val, Int.cast_add]
  rw [show y*S-((j.a:ℝ)+j.b*t+j.c*t^2)=(x*S-j.val t)+(y-x)*S by unfold val;ring]
  exact (abs_add_le _ _).trans (add_le_add (h h₁) (he h₂ h₁))

end Jet
end AppendixE.End.Table
