import ERank
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! E.8. Hessians of costs parametrized by a log ratio of affine masses.
The formulas below are bilinear forms on arbitrary real normed spaces. -/
noncomputable section
namespace WitsExt.Rank
open Real Filter Topology
set_option maxHeartbeats 1800000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m n : E → ℝ} {M N : E →L[ℝ] ℝ} {x : E}

def Affine (m : E → ℝ) (M : E →L[ℝ] ℝ) := ∀ y, HasFDerivAt m M y

theorem affine (M : E →L[ℝ] ℝ) (c : ℝ) : Affine (fun y => M y + c) M :=
  fun _ => M.hasFDerivAt.add_const c

def L (m n : E → ℝ) (x : E) := log (m x) - log (n x)
def h (m n : E → ℝ) (M N : E →L[ℝ] ℝ) (x : E) :=
  (m x)⁻¹ • M - (n x)⁻¹ • N
def b (m n : E → ℝ) (M N : E →L[ℝ] ℝ) (x : E) :=
  (1/2 : ℝ) • ((m x)⁻¹ • M + (n x)⁻¹ • N)

section
variable (hm : Affine m M) (hn : Affine n N) (mp : 0 < m x) (np : 0 < n x)
include hm hn mp np
theorem gradL : HasFDerivAt (L m n) (h m n M N x) x :=
  ((hm x).log mp.ne').sub ((hn x).log np.ne')

theorem gradSum :
    HasFDerivAt (fun y => (1/2 : ℝ) * log (m y*n y)) (b m n M N x) x := by
  apply ((((hm x).log mp.ne').add ((hn x).log np.ne')).const_smul (1/2 : ℝ)).congr_of_eventuallyEq
  filter_upwards [(hm x).continuousAt.eventually_ne mp.ne',
    (hn x).continuousAt.eventually_ne np.ne'] with y my ny
  simp [log_mul my ny]

theorem nearL :
    ∀ᶠ y in 𝓝 x, HasFDerivAt (L m n) (h m n M N y) y := by
  filter_upwards [(hm x).continuousAt.eventually_ne mp.ne',
    (hn x).continuousAt.eventually_ne np.ne'] with y my ny
  exact ((hm y).log my).sub ((hn y).log ny)

theorem secondL :
    let H := h m n M N x
    let B := b m n M N x
    HasFDerivAt (h m n M N) (-(H.smulRight B + B.smulRight H)) x := by
  dsimp only
  have ha := ((hasDerivAt_inv mp.ne').comp_hasFDerivAt x (hm x)).smul_const M
  have hb := ((hasDerivAt_inv np.ne').comp_hasFDerivAt x (hn x)).smul_const N
  have eq : -((h m n M N x).smulRight (b m n M N x) +
      (b m n M N x).smulRight (h m n M N x)) =
      ((-((m x)^2)⁻¹) • M).smulRight M - ((-((n x)^2)⁻¹) • N).smulRight N := by
    ext v w
    simp only [h,b,ContinuousLinearMap.smulRight_apply,neg_apply,
      add_apply,smul_apply,
      sub_apply, smul_eq_mul]
    ring
  rw [eq]
  exact ha.sub hb

theorem hessianL (v w : E) :
    fderiv ℝ (fderiv ℝ (L m n)) x v w =
      -(h m n M N x v * b m n M N x w + b m n M N x v * h m n M N x w) := by
  have hd := (secondL hm hn mp np).congr_of_eventuallyEq
    (show fderiv ℝ (L m n) =ᶠ[𝓝 x] h m n M N from
      (nearL hm hn mp np).mono fun _ hy => hy.fderiv)
  rw [hd.fderiv]
  simp

end

def chart (m n : E → ℝ) (x : E) := (x,L m n x)

variable {F : E × ℝ → ℝ}

/-- The covector F_xL + F_LL h / 2 - F_L b. -/
def correction (F : E × ℝ → ℝ) (z : E × ℝ) (H B : E →L[ℝ] ℝ) :=
  let A := fderiv ℝ (fderiv ℝ F) z
  (A (0,1)).comp (ContinuousLinearMap.inl ℝ E ℝ) +
    (A (0,1) (0,1) / 2) • H - (fderiv ℝ F z (0,1)) • B

theorem hessian (hm : Affine m M) (hn : Affine n N) (mp : 0 < m x) (np : 0 < n x)
    (hF : ContDiffAt ℝ 2 F (chart m n x)) (v w : E) :
    let z := chart m n x
    let H := h m n M N x
    let u := correction F z H (b m n M N x)
    fderiv ℝ (fderiv ℝ (F ∘ chart m n)) x v w =
      fderiv ℝ (fderiv ℝ F) z (v,0) (w,0) + H v * u w + u v * H w := by
  let H := h m n M N x
  let B := b m n M N x
  let J := fun y => (ContinuousLinearMap.id ℝ E).prod (h m n M N y)
  let P := ContinuousLinearMap.inr ℝ E ℝ
  have hj : HasFDerivAt (chart m n) (J x) x :=
    (hasFDerivAt_id _).prodMk (gradL hm hn mp np)
  have hk : HasFDerivAt J
      (((ContinuousLinearMap.compL ℝ E ℝ (E × ℝ)) P).comp
        (-(H.smulRight B + B.smulRight H))) x := by
    have ha := ((ContinuousLinearMap.compL ℝ E ℝ (E × ℝ)) P).hasFDerivAt.comp x
      (secondL hm hn mp np)
    apply (ha.const_add (ContinuousLinearMap.inl ℝ E ℝ)).congr_of_eventuallyEq
    filter_upwards with y
    ext t <;> simp [J,P]
  have hs := (hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hc := (hs.hasFDerivAt.comp x hj).clm_comp hk
  have hh : fderiv ℝ (F ∘ chart m n) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ F (chart m n y)).comp (J y)) := by
    filter_upwards [nearL hm hn mp np,
      hj.continuousAt.eventually (hF.eventually (by simp))] with y hy hfy
    exact ((hfy.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (show HasFDerivAt (chart m n) (J y) y from (hasFDerivAt_id _).prodMk hy)).fderiv
  have hess := hc.congr_of_eventuallyEq hh
  let z := chart m n x
  let A := fderiv ℝ (fderiv ℝ F) z
  let g := fderiv ℝ F z
  dsimp only
  rw [hess.fderiv]
  change g (P (-(H v * B w + B v * H w))) + A (v,H v) (w,H w) =
    A (v,0) (w,0) + H v * correction F z H B w + correction F z H B v * H w
  have hs' : A (v,0) (0,1) = A (0,1) (v,0) :=
    hF.isSymmSndFDerivAt (by simp) _ _
  have eu (y : E) : correction F z H B y =
      A (0,1) (y,0) + A (0,1) (0,1) / 2 * H y - g (0,1) * B y := rfl
  have split (y : E) : (y,H y) = (y,0) + H y • ((0,1) : E × ℝ) := by ext <;> simp
  have hp (r : ℝ) : P r = r • ((0,1) : E × ℝ) := by ext <;> simp [P]
  rw [eu,eu,hp,split v,split w]
  simp only [map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul,hs']
  ring

/-- The rank-two update in E.8, written without a basis. -/
def update (H U : E →L[ℝ] ℝ) := H.smulRight U + U.smulRight H

theorem update_span (H U : E →L[ℝ] ℝ) (v : E) :
    update H U v ∈ Submodule.span ℝ ({H,U} : Set (E →L[ℝ] ℝ)) := by
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ (H v) (Submodule.subset_span (by simp : U ∈ ({H,U} : Set _)))
  · exact Submodule.smul_mem _ (U v) (Submodule.subset_span (by simp : H ∈ ({H,U} : Set _)))

theorem quadratic (hm : Affine m M) (hn : Affine n N) (mp : 0 < m x) (np : 0 < n x)
    (hF : ContDiffAt ℝ 2 F (chart m n x)) (v : E) :
    let z := chart m n x
    let H := h m n M N x
    let u := correction F z H (b m n M N x)
    fderiv ℝ (fderiv ℝ (F ∘ chart m n)) x v v =
      fderiv ℝ (fderiv ℝ F) z (v,0) (v,0) + update H u v v := by
  dsimp only
  rw [hessian hm hn mp np hF]
  simp [update,add_assoc]

#print axioms hessianL
#print axioms hessian
#print axioms update_span
#print axioms quadratic
end WitsExt.Rank
