import EFitBase

/-! The fixed-mean lower comparison, with the predictor kept in physical
coordinates on both sides. The signs of the cubic terms may differ. -/
noncomputable section
namespace AppendixE.Fit.Fixed
open MeasureTheory Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

structure Side where
  A : ℝ
  a : ℝ
  model : ℝ
  b : ℝ
  b4 : ℝ
  η : ℝ
  ℓ : ℝ
  nonneg : 0 ≤ b4
  pen : 0 ≤ η
  pos : 0 < ℓ

namespace Side
variable (s : Side)
def χ (u : ℝ) := s.a-s.model-2*s.η*u
def T (u w : ℝ) := 2*s.χ u*w+3*s.b*(w^2-u)
def pred (u w : ℝ) := s.A+s.η*u^2+s.χ u*w^2+s.b*(w^3-3*u*w)
  -2*s.b4*w^4-(s.T u w)^2/(4*s.ℓ)
def corr (u y w : ℝ) := s.pred u w+s.ℓ*(y-w+s.T u w/(2*s.ℓ))^2
def charge (u y w : ℝ) := s.A+(0.52+s.a)*y^2+(0.52+s.model)*(w^2-2*y*w)
  +s.b*(y^3-3*u*y)-s.b4*y^4
def ok (u v r h : ℝ) :=
  s.ℓ ≤ 0.52+s.a-|s.b| *(r+2*h)-2*s.b4*(r+h)^2-s.η*(2*u+8*v)

theorem expand (u y w : ℝ) : s.corr u y w =
    s.A+s.η*u^2+s.χ u*w^2+s.b*(w^3-3*u*w)-2*s.b4*w^4+
      s.ℓ*(y-w)^2+s.T u w*(y-w) := by
  have h := s.pos
  unfold corr pred
  field_simp
  ring

theorem point {u v r h y w : ℝ} (hs : s.ok u v r h) (hy : |y| ≤ r) (hw : |w| ≤ h) :
    s.corr u y w + s.η*(2*u*y^2-u^2+8*v*(y-w)^2) ≤ s.charge u y w := by
  have h₁ : y^4 ≤ 2*w^4+2*(r+h)^2*(y-w)^2 := by
    have hq : (y+w)^2 ≤ (r+h)^2 := by
      rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add hy hw)) _
    linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (y-w)),sq_nonneg (y^2-2*w^2)]
  have h₂ : s.b*(y+2*w) ≥ -(|s.b| *(r+2*h)) := by
    apply le_trans _ (neg_abs_le (s.b*(y+2*w)))
    rw [abs_mul]
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hy (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith))
  rw [s.expand]
  unfold charge T χ
  unfold ok at hs
  linarith only [mul_le_mul_of_nonneg_left h₁ s.nonneg,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (y-w)),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (y-w))]

end Side

theorem variance_arithmetic {ν W e u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ 2*v/3)
    (hn : ν ≤ v) (hp : 0 ≤ ν) (he : 0 ≤ e)
    (hc : (ν-W)^2 ≤ 2*(ν+W)*e) :
    ν^2 ≤ 2*u*ν-u^2+8*v*e+2*(W-u)^2 := by
  rcases le_total (ν+W) (2*v) with h|h
  · linarith only [mul_le_mul_of_nonneg_right h he,hc,sq_nonneg (ν+u-2*W)]
  have hv : 0 ≤ v := hp.trans hn
  rcases le_total u ν with hh|hh
  · nlinarith only [sq_nonneg (W-u),mul_nonneg hv he,
      mul_nonneg (show 0 ≤ W-ν by linarith) (show 0 ≤ W+ν-2*u by linarith)]
  have hw : 2*u ≤ W := by linarith
  nlinarith only [sq_nonneg (W-u),mul_nonneg hv he,
    mul_nonneg (show 0 ≤ W-ν by linarith) (show 0 ≤ W+ν-2*u by linarith)]

end AppendixE.Fit.Fixed

end


/-! Conditional comparison on an arbitrary probability space. -/
noncomputable section
namespace AppendixE.Fit.Fixed
open MeasureTheory Set Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

structure Model (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  Y : Ω → ℝ
  w : Ω → ℝ
  mY : Measurable Y
  mw : Measurable w
  zero : (∫ x, Y x ∂μ) = 0
  r : ℝ
  h : ℝ
  yb : ∀ᵐ x ∂μ, |Y x| ≤ r
  wb : ∀ᵐ x ∂μ, |w x| ≤ h

attribute [instance] Model.prob
namespace Model
variable {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)

def ν := ∫ x, M.Y x ^ 2 ∂M.μ
def W := ∫ x, M.w x ^ 2 ∂M.μ
def e := ∫ x, (M.Y x - M.w x)^2 ∂M.μ

theorem int (F : ℝ → ℝ → ℝ) (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Integrable (fun x => F (M.Y x) (M.w x)) M.μ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuousOn (s:=Icc (-M.r) M.r ×ˢ Icc (-M.h) M.h))
  refine (integrable_const C).mono'
    (hc.measurable.comp (M.mY.prodMk M.mw)).aestronglyMeasurable ?_
  filter_upwards [M.yb,M.wb] with x hx hw
  exact hC (M.Y x,M.w x) ⟨abs_le.mp hx,abs_le.mp hw⟩

theorem iy : Integrable (fun x => M.Y x^2) M.μ := M.int (fun y _ => y^2) (by fun_prop)
theorem iw : Integrable (fun x => M.w x^2) M.μ := M.int (fun _ w => w^2) (by fun_prop)
theorem ie : Integrable (fun x => (M.Y x-M.w x)^2) M.μ := M.int (fun y w => (y-w)^2) (by fun_prop)

theorem cs : (M.ν-M.W)^2 ≤ 2*(M.ν+M.W)*M.e := by
  let q := 2*(M.ν+M.W)
  let c := M.ν-M.W
  have hp : 0 ≤ M.ν := integral_nonneg fun _ => sq_nonneg _
  have hw : 0 ≤ M.W := integral_nonneg fun _ => sq_nonneg _
  by_cases hh : q = 0
  · unfold q at hh
    rw [show M.ν = 0 by linarith,show M.W = 0 by linarith]; simp
  have hq : 0 < q := lt_of_le_of_ne (by unfold q; positivity) (Ne.symm hh)
  have hz := integral_mono
    ((M.iy.sub M.iw).const_mul (2*q*c))
    ((M.ie.const_mul (q^2)).add ((M.iy.add M.iw).const_mul (2*c^2)))
    (fun x => by
      simp only [Pi.sub_apply,Pi.add_apply]
      linarith only [sq_nonneg (q*(M.Y x-M.w x)-c*(M.Y x+M.w x)),
        sq_nonneg (c*(M.Y x-M.w x))])
  simp only [Pi.add_apply,Pi.sub_apply] at hz
  have isum : Integrable (fun x => M.Y x^2 + M.w x^2) M.μ := M.iy.add M.iw
  rw [integral_const_mul,integral_sub M.iy M.iw,
    integral_add (M.ie.const_mul _) (isum.const_mul _),
    integral_const_mul,integral_const_mul,integral_add M.iy M.iw] at hz
  change 2*q*c*(M.ν-M.W) ≤ q^2*M.e+2*c^2*(M.ν+M.W) at hz
  apply (mul_le_mul_iff_right₀ hq).mp
  unfold c q at *
  linarith only [hz]

theorem icorr (s : Side) (u : ℝ) : Integrable (fun x => s.corr u (M.Y x) (M.w x)) M.μ :=
  M.int (s.corr u) (by unfold Side.corr Side.pred Side.T; fun_prop)

theorem icharge (s : Side) (u : ℝ) : Integrable (fun x => s.charge u (M.Y x) (M.w x)) M.μ :=
  M.int (s.charge u) (by unfold Side.charge; fun_prop)

def lower (s : Side) (u : ℝ) :=
  (∫ x, s.corr u (M.Y x) (M.w x) ∂M.μ)-2*s.η*(M.W-u)^2

theorem single {s : Side} {u v : ℝ} (hs : s.ok u v M.r M.h) (hu : 0 ≤ u)
    (huv : u ≤ 2*v/3) (hn : M.ν ≤ v) :
    M.lower s u + s.η*M.ν^2 ≤ ∫ x, s.charge u (M.Y x) (M.w x) ∂M.μ := by
  have hp : 0 ≤ M.ν := integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ M.e := integral_nonneg fun _ => sq_nonneg _
  have hz := variance_arithmetic hu huv hn hp he M.cs
  have ix' : Integrable (fun x => 2*u*M.Y x^2-u^2) M.μ :=
    (M.iy.const_mul (2*u)).sub (integrable_const (u^2))
  have ix : Integrable (fun x => 2*u*M.Y x^2-u^2+8*v*(M.Y x-M.w x)^2) M.μ :=
    ix'.add (M.ie.const_mul (8*v))
  have hl := integral_mono_ae ((M.icorr s u).add (ix.const_mul s.η)) (M.icharge s u)
    (by filter_upwards [M.yb,M.wb] with x hx hw; exact s.point hs hx hw)
  simp only [Pi.add_apply] at hl
  rw [integral_add (M.icorr s u) (ix.const_mul _),integral_const_mul,
    integral_add ix' (M.ie.const_mul _),
    integral_sub (M.iy.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_const_mul] at hl
  apply le_trans _ hl
  unfold lower
  change _ ≤ _ + s.η*(2*u*M.ν-u^2+8*v*M.e)
  linarith only [mul_le_mul_of_nonneg_left hz s.pen]

end Model
end AppendixE.Fit.Fixed

end


noncomputable section
namespace AppendixE.Fit.Fixed
open MeasureTheory Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

def D (s t : Side) := 1.04+s.model+t.model
def Side.poly (s : Side) (y : ℝ) := s.A+s.a*y^2+s.b*y^3-s.b4*y^4
def predict (s t : Side) (X b : ℝ) := 0.04*(X-b)/D s t
def expense (s t : Side) (X z y : ℝ) :=
  0.04*(X-z-y)^2 + y^2 + s.poly y + t.poly y

theorem centered (s t : Side) (z b X y w u : ℝ) (hp : D s t * w = 0.04*(X-b)) :
    0.04*(X-z)^2 - D s t*w^2 + s.charge u y w + t.charge u y w =
    expense s t X z y + (0.08*(b-z)-3*u*(s.b+t.b))*y := by
  unfold Side.charge expense Side.poly
  unfold D at *
  linarith only [congrArg (fun k => k*y) hp]

namespace Model
variable {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)

theorem conditional {s t : Side} {u v : ℝ} (hs : s.ok u v M.r M.h) (ht : t.ok u v M.r M.h)
    (hu : 0 ≤ u) (huv : u ≤ 2*v/3) (hn : M.ν ≤ v) (hd : 0 < D s t)
    (X : Ω → ℝ) (b z : ℝ) (hw : ∀ᵐ x ∂M.μ, M.w x = predict s t (X x) b) :
    Integrable (fun x => expense s t (X x) z (M.Y x)) M.μ ∧
    (∫ x, 0.04*(X x-z)^2-D s t*(M.w x)^2 ∂M.μ) + M.lower s u + M.lower t u ≤
    (∫ x, expense s t (X x) z (M.Y x) ∂M.μ) - (s.η+t.η)*M.ν^2 := by
  let a := 0.08*(b-z)-3*u*(s.b+t.b)
  let F := fun x => 0.04*(X x-z)^2 - D s t*(M.w x)^2
  let G := fun x => expense s t (X x) z (M.Y x)
  have he : ∀ᵐ x ∂M.μ, D s t*M.w x = 0.04*(X x-b) := by
    filter_upwards [hw] with x hx
    rw [hx,predict,mul_div_cancel₀ _ hd.ne']
  have hi : Integrable F M.μ := by
    apply (M.int (fun _ w => 0.04*(b+25*D s t*w-z)^2-D s t*w^2) (by fun_prop)).congr
    filter_upwards [he] with x hx
    rw [show b+25*D s t*M.w x=X x by linarith only [hx]]
  have hY := (M.int (fun y _ => y) (by fun_prop)).const_mul a
  have hG := (hi.add (M.icharge s u)).add (M.icharge t u)
  have eq : (fun x => F x + s.charge u (M.Y x) (M.w x) + t.charge u (M.Y x) (M.w x)) =ᵐ[M.μ]
      (fun x => G x + a*M.Y x) := he.mono fun x hx => centered s t z b (X x) (M.Y x) (M.w x) u hx
  have ig : Integrable G M.μ := (hG.sub hY).congr (by
    filter_upwards [eq] with x hx
    simp only [Pi.sub_apply,Pi.add_apply]; rw [hx,add_sub_cancel_right])
  have ih : Integrable (fun x => F x+s.charge u (M.Y x) (M.w x)) M.μ := hi.add (M.icharge s u)
  have hid := integral_congr_ae eq
  rw [integral_add ih (M.icharge t u),
    integral_add hi (M.icharge s u),integral_add ig hY,integral_const_mul,
    M.zero,mul_zero,add_zero] at hid
  refine ⟨ig,?_⟩
  unfold F G at hid
  linarith only [hid,M.single hs hu huv hn,M.single ht hu huv hn]

#print axioms conditional
end Model
end AppendixE.Fit.Fixed
