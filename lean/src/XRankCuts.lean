import XRank

/-! E.8. The three switch coordinates and the exact directional formula for
the moving integrals. This uses the same two-covector update as XRank. -/
noncomputable section
namespace WitsExt.Rank
open Real AppendixE.Rank AppendixE.Rank.Overlap
set_option maxHeartbeats 2400000

abbrev Cuts := Fin 3 → ℝ
def coord (j : Fin 3) : Cuts →L[ℝ] ℝ := ContinuousLinearMap.proj j
def leftMass := coord 1 - coord 0
def rightMass := coord 2 - coord 1
def cutH (x : Cuts) := h leftMass rightMass leftMass rightMass x

theorem cutH_apply (x v : Cuts) :
    cutH x v = H (x 1-x 0) (x 2-x 1) (v 0) (v 1) (v 2) := by
  change (x 1-x 0)⁻¹ * (v 1-v 0) - (x 2-x 1)⁻¹ * (v 2-v 1) = _
  unfold H
  ring

/-- The paper's three coefficients t_j=h_j u*_j. -/
def cutT (F G : Primitive) (x : Cuts) (l k : ℝ) : Cuts →L[ℝ] ℝ :=
  let m := x 1-x 0
  let n := x 2-x 1
  let u := (1 - fbar F (x 0) (x 1) l k - fbar G (x 1) (x 2) (-l) k)/2
  let r := centered F (x 0) (x 1) l k
  let s := centered G (x 1) (x 2) (-l) k
  ((-1/m)*(u-r (x 0))) • coord 0 +
    ((1/m+1/n)*(u-average m n (r (x 1)) (s (x 1)))) • coord 1 +
    ((-1/n)*(u-s (x 2))) • coord 2

theorem cutT_apply (F G : Primitive) (x v : Cuts) (l k : ℝ) :
    cutT F G x l k v = tilt F G (x 0) (x 1) (x 2) l k (v 0) (v 1) (v 2) := by
  simp only [cutT,add_apply,smul_apply,smul_eq_mul,tilt,T]
  change _ * v 0 + _ * v 1 + _ * v 2 = _
  ring

theorem cut_hessian {x : Cuts} {F : Cuts × ℝ → ℝ} (hm : x 0 < x 1) (hn : x 1 < x 2)
    (hf : ContDiffAt ℝ 2 F (chart leftMass rightMass x)) (v w : Cuts) :
    let z := chart leftMass rightMass x
    let u := correction F z (cutH x) (b leftMass rightMass leftMass rightMass x)
    fderiv ℝ (fderiv ℝ (F ∘ chart leftMass rightMass)) x v w =
      fderiv ℝ (fderiv ℝ F) z (v,0) (w,0) + update (cutH x) u v w := by
  have ma : Affine leftMass leftMass := fun _ => leftMass.hasFDerivAt
  have na : Affine rightMass rightMass := fun _ => rightMass.hasFDerivAt
  have mp : 0 < leftMass x := sub_pos.mpr hm
  have np : 0 < rightMass x := sub_pos.mpr hn
  dsimp only
  rw [hessian ma na mp np hf]
  simp [update,cutH,add_assoc]

/-- The archived integral computation uses absolutely continuous mass
coordinates. Its fixed terms are diagonal and its correction is the
quadratic form associated with the symmetric update -κ(htᵀ + thᵀ). -/
theorem cut_integral (F G : Primitive) {f g : ℝ → ℝ} (hf : Law f) (hg : Law g)
    {d : ℝ} (hd : 0 < d) {x : Cuts} (hm : x 0 < x 1) (hn : x 1 < x 2) (v : Cuts) :
    let l := log (leftMass x / rightMass x)
    let k := d^2*kappa f g (leftMass x) (rightMass x)
    let D := fixed F (x 0) (x 1) l (v 0) (v 1) + fixed G (x 1) (x 2) (-l) (v 1) (v 2)
    HasDerivAt (deriv (along F G f g d (x 0) (x 1) (x 2) (v 0) (v 1) (v 2)))
      (D - k * update (cutH x) (cutT F G x l k) v v) 0 := by
  have hr := rank_integral F G hf hg hd (sub_pos.mpr hm) (sub_pos.mpr hn) (v 0) (v 1) (v 2)
  dsimp only at hr ⊢
  rw [show leftMass x = x 1 - x 0 from rfl, show rightMass x = x 2 - x 1 from rfl]
  simp only [update,add_apply,ContinuousLinearMap.smulRight_apply,smul_apply,
    smul_eq_mul,cutH_apply,cutT_apply]
  apply hr.congr_deriv
  unfold curvature
  ring

#print axioms cut_hessian
#print axioms cut_integral
end WitsExt.Rank
