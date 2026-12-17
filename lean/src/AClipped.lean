import APrice
import XShift

/-! Instantiation on the Type 1 branch with the clipped shift. -/
noncomputable section
namespace WitsExt.Site
open Set AppendixC.Source
set_option maxHeartbeats 1800000

theorem type_one {e d dd : ℝ → ℝ} {m : ℝ}
    (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdm : d m = 0) (hem : e m ≤ 0.11) (hcurv : ∀ x, 1.24 - 4*e x ≤ dd x) :
    ∃ z ∈ uIcc m 0, d z = -(2/25)*tilt z ∧ |m-z| < 0.15 ∧
      |m-z| ≤ 2*|tilt z|/19 ∧ |m-z| ≤ |z|/76 ∧
      (∀ x ∈ uIcc m z, e x < 0.12) ∧
      ∀ x ∈ uIcc m z, d x = -(2/25)*tilt x → x = z := by
  have hdc : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ht : Continuous tilt := by unfold tilt; fun_prop
  have ht0 : tilt 0 = 0 := by norm_num [tilt]
  have hm : 0 ≤ m * tilt m := by
    unfold tilt
    rcases le_total 0 m with h|h
    · exact mul_nonneg h (le_max_of_le_right (le_min (by norm_num) (by linarith)))
    exact mul_nonneg_of_nonpos_of_nonpos h (max_le (by norm_num)
      (min_le_of_right_le (by linarith)))
  have hB (x : ℝ) : |tilt x| ≤ 1.4 := by
    rw [tilt,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨z,hz,hmatch,hbound,hseg,hfirst⟩ :=
    shift he hdc hdm (show e m < 0.12 by linarith)
      (show (0:ℝ) < 0.76 by norm_num) (show (0:ℝ) ≤ 1/25 by norm_num)
      (fun x _ hx => ⟨_,hd x, by linarith only [hcurv x,hx]⟩) ht hm ht0
      (fun x _ => hB x) (by linarith only [hem])
  have htz : |tilt z| ≤ |z|/8 := by
    rw [tilt,abs_le]
    have h := abs_nonneg z
    exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith [neg_le_abs z])),
      max_le (by linarith) (min_le_of_right_le (by linarith [le_abs_self z]))⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.76)] at hbound
  exact ⟨z,hz,by linarith only [hmatch],by linarith only [hbound,hB z],
    by linarith only [hbound],by linarith only [htz,hbound],
    fun x hx => (hseg x hx).1,fun x hx h => hfirst x hx (by linarith only [h])⟩

theorem type_one_old {e d dd : ℝ → ℝ} {m : ℝ}
    (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdm : d m = 0) (hem : e m ≤ 0.11) (hcurv : ∀ x, 1.24 - 4*e x ≤ dd x) :
    ∃ z, z ∈ uIcc m 0 ∧ d z = -(2/25)*tilt z ∧ |m-z| < 0.15 ∧
      |m-z| ≤ 2*|tilt z|/19 ∧ e z ≤ 0.12 ∧
      ∀ w ∈ uIcc m z, d w = -(2/25)*tilt w → w = z := by
  obtain ⟨z,hz,hmatch,hnear,hbound,_,hseg,hfirst⟩ := type_one he hd hdm hem hcurv
  exact ⟨z,hz,hmatch,hnear,hbound,(hseg z right_mem_uIcc).le,hfirst⟩
end WitsExt.Site

/-! The common cap and the displacement estimate used by the site construction. -/
noncomputable section
namespace AppendixA
open Set AppendixC.Source
set_option maxHeartbeats 1500000

theorem site_type1_strong {e d dd : ℝ → ℝ} {m : ℝ}
    (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdm : d m = 0) (hem : e m ≤ 0.11) (hcurv : ∀ x, 1.24 - 4*e x ≤ dd x) :
    ∃ z, z ∈ uIcc m 0 ∧ d z = -(2/25)*tilt z ∧ |m-z| < 0.15 ∧
      |m-z| ≤ 2*|tilt z|/19 ∧ e z ≤ 0.12 ∧
      ∀ w ∈ uIcc m z, d w = -(2/25)*tilt w → w = z :=
  WitsExt.Site.type_one_old he hd hdm hem hcurv

def clipped (A : Bool) (z ξ x : ℝ) := min 0.48 (price A z ξ x)

end AppendixA

namespace WitsExt.Site
open Set AppendixA AppendixC.Source AppendixC.Source.Book

theorem clipped_joint (A : Bool) (z ξ x w η y : ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u+v=1)
    (ha : tilt (u*z+v*w)=u*tilt z+v*tilt w) :
    u*(clipped A z ξ x-(x-z)^2/25)+v*(clipped A w η y-(y-w)^2/25) ≤
    clipped A (u*z+v*w) (u*ξ+v*η) (u*x+v*y) - (u*x+v*y-(u*z+v*w))^2/25 := by
  have he : (benchmark A).τ (u*z+v*w)=u*(benchmark A).τ z+v*(benchmark A).τ w := by
    cases A <;> simp [benchmark,ha]
  have h := (benchmark_joint A).clip 0.48 z ξ x w η y (mem_univ _) (mem_univ _)
    u v hu hv huv he
  simp only [benchmark] at h
  unfold clipped
  linarith only [h]

end WitsExt.Site

namespace AppendixA
open Set AppendixC.Source

theorem clipped_joint (A : Bool) (z ξ x w η y : ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u+v=1)
    (ha : tilt (u*z+v*w)=u*tilt z+v*tilt w) :
    u*(clipped A z ξ x-(x-z)^2/25)+v*(clipped A w η y-(y-w)^2/25) ≤
    clipped A (u*z+v*w) (u*ξ+v*η) (u*x+v*y) - (u*x+v*y-(u*z+v*w))^2/25 :=
  WitsExt.Site.clipped_joint A z ξ x w η y hu hv huv ha

theorem clipped_concave_mark (A : Bool) (z x : ℝ) :
    ConcaveOn ℝ univ (fun ξ => clipped A z ξ x) := by
  refine ⟨convex_univ,?_⟩
  intro ξ _ η _ u v hu hv huv
  simp only [smul_eq_mul]
  have c (x : ℝ) : u*x+v*x=x := by rw [← add_mul,huv,one_mul]
  have h := clipped_joint A z ξ x z η x hu hv huv (by rw [c,c])
  rw [c z,c x] at h
  linarith only [h, c ((x-z)^2/25)]

theorem clipped_concave_state (A : Bool) (z ξ : ℝ) :
    ConcaveOn ℝ univ (fun x => clipped A z ξ x-x^2/25) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  have c (x : ℝ) : u*x+v*x=x := by rw [← add_mul,huv,one_mul]
  have h := clipped_joint A z ξ x z ξ y hu hv huv (by rw [c,c])
  rw [c z,c ξ] at h
  linarith only [h,c (z^2)]

theorem clipped_concave_site (A : Bool) (ξ x : ℝ) {S : Set ℝ} (hc : Convex ℝ S)
    (ha : ∃ s : ℝ, ∀ z w : ℝ, z ∈ S → w ∈ S → tilt w = tilt z + s*(w-z)) :
    ConcaveOn ℝ S (fun z => clipped A z ξ x-z^2/25) := by
  refine ⟨hc,?_⟩
  intro z hz w hw u v hu hv huv
  simp only [smul_eq_mul]
  have hmem : u*z+v*w ∈ S := hc hz hw hu hv huv
  obtain ⟨s,hs⟩ := ha
  have hτ : tilt (u*z+v*w)=u*tilt z+v*tilt w := by
    rw [hs _ _ hz hmem,hs _ _ hz hw,show v=1-u by linarith]
    ring
  have c (x : ℝ) : u*x+v*x=x := by rw [← add_mul,huv,one_mul]
  have h := clipped_joint A z ξ x w ξ x hu hv huv hτ
  rw [c x,c ξ] at h
  linarith only [h,c (x^2)]

theorem clipped_concave_cell (A : Bool) (ξ x : ℝ) (i : ℤ) :
    ConcaveOn ℝ (Icc ((i:ℝ)/20) (((i:ℝ)+1)/20)) (fun z => clipped A z ξ x-z^2/25) :=
  clipped_concave_site A ξ x (convex_Icc _ _) (tilt_affine i)

#print axioms site_type1_strong
#print axioms clipped_joint
#print axioms clipped_concave_mark
#print axioms clipped_concave_state
#print axioms clipped_concave_site
#print axioms clipped_concave_cell
end AppendixA
