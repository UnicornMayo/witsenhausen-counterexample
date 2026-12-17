import EFitComponent

/-! A single affine lifting theorem for the value and the first four
coefficients of the risk at a displaced action. -/
noncomputable section
namespace AppendixE.Fit.Pair
open MeasureTheory Filter Topology Real AppendixA Free
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def shape (d t y : ℝ) := (d-y-t)*ker t y
def val (d t x B : ℝ) := (d-x-(2-B)*t)*exp (x*t-B*t^2/2)
def P₀ (d y : ℝ) := d-y
def P₁ (d y : ℝ) := (d-y)*y-1
def P₂ (d y : ℝ) := (d-y)*b2 y-y
def P₃ (d y : ℝ) := (d-y)*b3 y-b2 y
def F₀ (d x : ℝ) := d-x
def F₁ (d x B : ℝ) := (d-x)*x-(2-B)
def F₂ (d x B : ℝ) := (d-x)*(x^2-B)/2-(2-B)*x
def F₃ (d x B : ℝ) := (d-x)*(x^3-3*B*x)/6-(2-B)*(x^2-B)/2
def combo (d a b c e j y : ℝ) := a+b*P₀ d y+c*P₁ d y+e*P₂ d y+j*P₃ d y
def model (d a b c e j x B : ℝ) :=
  a+b*F₀ d x+c*F₁ d x B+e*F₂ d x B+j*F₃ d x B

theorem shape_avg (d t x h : ℝ) :
    Integrable (fun z => phi z*shape d t (x+h*z)) volume ∧
    (∫ z, phi z*shape d t (x+h*z)) = val d t x (1-h^2) := by
  let u := exp (x*t-(1-h^2)*t^2/2)
  let w := d-x-(2-(1-h^2))*t
  have he (z : ℝ) : phi z*shape d t (x+h*z) =
      u*(w*basis 0 (z-h*t)-h*basis 1 (z-h*t)) := by
    have hh : ker t (x+h*z) = u*ker (h*t) z := by
      unfold ker u;rw [←exp_add];congr 1;ring
    unfold shape basis
    rw [hh,shifted];unfold w;ring
  simp_rw [he]
  have hi := ((integ 0).comp_sub_right (h*t)).const_mul w
  have hj := ((integ 1).comp_sub_right (h*t)).const_mul h
  refine ⟨(hi.sub hj).const_mul u,?_⟩
  rw [integral_const_mul,integral_sub hi hj,integral_const_mul,integral_const_mul,
    integral_sub_right_eq_self,integral_sub_right_eq_self,mass,mean]
  unfold val w u;ring

theorem combo_avg (d a b c e j x h : ℝ) :
    Integrable (fun z => phi z*combo d a b c e j (x+h*z)) volume ∧
    (∫ z, phi z*combo d a b c e j (x+h*z)) = model d a b c e j x (1-h^2) := by
  let C := -c+e*d/2
  let D := -e/2+j*d/6
  let E := -j/6
  let α := combo d a b c e j x
  let β := h*(-b+c*d-e/2-j*d/2+2*C*x+3*D*x^2+4*E*x^3)
  let γ := h^2*(C+3*D*x+6*E*x^2)
  let δ := h^3*(D+4*E*x)
  let ε := h^4*E
  have he (z : ℝ) : phi z*combo d a b c e j (x+h*z) =
      α*basis 0 z+β*basis 1 z+γ*basis 2 z+δ*basis 3 z+ε*basis 4 z := by
    unfold α β γ δ ε C D E combo P₀ P₁ P₂ P₃ basis b2 b3
    ring
  simp_rw [he]
  have h₀ := (integ 0).const_mul α
  have h₁ := (integ 1).const_mul β
  have h₂ := (integ 2).const_mul γ
  have h₃ := (integ 3).const_mul δ
  have h₄ := (integ 4).const_mul ε
  have i₁ : Integrable (fun z => α*basis 0 z+β*basis 1 z) volume := h₀.add h₁
  have i₂ : Integrable (fun z => α*basis 0 z+β*basis 1 z+γ*basis 2 z) volume := i₁.add h₂
  have i₃ : Integrable (fun z => α*basis 0 z+β*basis 1 z+γ*basis 2 z+δ*basis 3 z) volume := i₂.add h₃
  refine ⟨i₃.add h₄,?_⟩
  rw [integral_add i₃ h₄,integral_add i₂ h₃,integral_add i₁ h₂,integral_add h₀ h₁]
  have m2 : (∫ z, basis 2 z) = 1 := by have hm := recur 0; norm_num [mass] at hm; exact hm
  have m3 : (∫ z, basis 3 z) = 0 := by have hm := recur 1; norm_num [mean] at hm; exact hm
  have m4 : (∫ z, basis 4 z) = 3 := by have hm := recur 2; norm_num [m2] at hm; exact hm
  simp only [integral_const_mul,mass,mean,m2,m3,m4,mul_zero]
  unfold model F₀ F₁ F₂ F₃ α γ ε C D E combo P₀ P₁ P₂ P₃ b2 b3
  ring

variable (P : Pair)
def coeff (F : ℝ → ℝ) := P.d * ∫ y, phi y * P.r y * F y
def C := P.coeff (fun _ => 1)
def c₀ := P.coeff (P₀ P.d)
def c₁ := P.coeff (P₁ P.d)
def c₂ := P.coeff (P₂ P.d)
def c₃ := P.coeff (P₃ P.d)

theorem coeff_int (a b c e j : ℝ) :
    Integrable (fun y => phi y*P.r y*combo P.d a b c e j y) volume := by
  have hi : Integrable (fun y => phi y*combo P.d a b c e j y) volume := by
    simpa only [one_mul,zero_add] using (combo_avg P.d a b c e j 0 1).1
  exact (P.times hi).congr (.of_forall fun _ => by ring)

theorem combination (a b c e j : ℝ) :
    P.coeff (combo P.d a b c e j) = a*P.C+b*P.c₀+c*P.c₁+e*P.c₂+j*P.c₃ := by
  let w := fun y => phi y * P.r y
  have h₀ : Integrable (fun y => w y*1) volume := by simpa [w] using P.times Tail.int_phi
  have h₁ : Integrable (fun y => w y*P₀ P.d y) volume := by simpa [w,combo] using P.coeff_int 0 1 0 0 0
  have h₂ : Integrable (fun y => w y*P₁ P.d y) volume := by simpa [w,combo] using P.coeff_int 0 0 1 0 0
  have h₃ : Integrable (fun y => w y*P₂ P.d y) volume := by simpa [w,combo] using P.coeff_int 0 0 0 1 0
  have h₄ : Integrable (fun y => w y*P₃ P.d y) volume := by simpa [w,combo] using P.coeff_int 0 0 0 0 1
  have i₁ : Integrable (fun y => a*(w y*1)+b*(w y*P₀ P.d y)) volume :=
    (h₀.const_mul a).add (h₁.const_mul b)
  have i₂ : Integrable (fun y => a*(w y*1)+b*(w y*P₀ P.d y)+c*(w y*P₁ P.d y)) volume :=
    i₁.add (h₂.const_mul c)
  have i₃ : Integrable (fun y => a*(w y*1)+b*(w y*P₀ P.d y)+c*(w y*P₁ P.d y)+e*(w y*P₂ P.d y)) volume :=
    i₂.add (h₃.const_mul e)
  have he (y : ℝ) : phi y*P.r y*combo P.d a b c e j y =
      a*(w y*1)+b*(w y*P₀ P.d y)+c*(w y*P₁ P.d y)+e*(w y*P₂ P.d y)+j*(w y*P₃ P.d y) := by
    unfold w combo;ring
  unfold C c₀ c₁ c₂ c₃ coeff
  simp_rw [he]
  rw [integral_add i₃ (h₄.const_mul _),integral_add i₂ (h₃.const_mul _),
    integral_add i₁ (h₂.const_mul _),integral_add (h₀.const_mul _) (h₁.const_mul _)]
  simp only [integral_const_mul,w]; ring

theorem lift (a b c e j k t : ℝ)
    (hs : ∀ B : ℝ, 0 ≤ B → B < 1 → 0 ≤
      model P.d a b c e j (P.center B) B + k*val P.d t (P.center B) B) :
    0 ≤ a*P.C+b*P.c₀+c*P.c₁+e*P.c₂+j*P.c₃ + k*P.excess t := by
  let G := combo P.d a b c e j
  let H := shape P.d t
  let F (y : ℝ) := G y+k*H y
  have hf : Measurable F := by
    unfold F G H combo P₀ P₁ P₂ P₃ b2 b3 shape ker; fun_prop
  have hw (x h : ℝ) : Integrable (fun z => phi z*F (x+h*z)) volume ∧
      (∫ z, phi z*F (x+h*z)) =
       model P.d a b c e j x (1-h^2)+k*val P.d t x (1-h^2) := by
    have he (z : ℝ) : phi z*F (x+h*z) = phi z*G (x+h*z) + k*(phi z*H (x+h*z)) := by
      unfold F;ring
    simp_rw [he]
    have ha := combo_avg P.d a b c e j x h
    have hb := shape_avg P.d t x h
    refine ⟨ha.1.add (hb.1.const_mul _),?_⟩
    unfold G H
    rw [integral_add ha.1 (hb.1.const_mul _),integral_const_mul,ha.2,hb.2]
  have hi : Integrable (fun y => phi (y-P.d/2)*F y) volume := by
    simpa only [one_mul,add_sub_cancel] using (hw (P.d/2) 1).1.comp_sub_right (P.d/2)
  have hd := P.components F hf hi (by
    intro B h₀ h₁
    rw [(hw _ _).2,sq_sqrt (sub_nonneg.mpr h₁.le),sub_sub_cancel]
    exact hs B h₀ h₁)
  have hh : Integrable (fun y => phi y*P.r y*shape P.d t y) volume := by
    exact (P.priced_int t).congr (.of_forall fun y => by dsimp only [shape];rw [shifted];ring)
  have he (y : ℝ) : phi y*P.r y*F y = phi y*P.r y*G y+k*(phi y*P.r y*H y) := by
    unfold F;ring
  simp_rw [he] at hd
  unfold G H at hd
  rw [integral_add (P.coeff_int a b c e j) (hh.const_mul _),integral_const_mul] at hd
  rw [←P.combination,P.price_ker]
  unfold coeff
  unfold shape at hd
  linarith only [mul_nonneg P.pd.le hd]

#print axioms lift
end AppendixE.Fit.Pair
