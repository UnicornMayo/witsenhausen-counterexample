import EFitWindow
import EFitInputs

/-! The polynomial operations in vec, plus, dot and incidence, expressed
in the same monomial order as the numerical verifier. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real MeasureTheory Set AppendixD.Force End.Ref
set_option maxHeartbeats 3300000
set_option maxRecDepth 8400

structure Vec where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ

def Vec.plus (a b : Vec) (s : ℝ) : Vec := ⟨a.c₀+s*b.c₀,a.c₁+s*b.c₁,
  a.c₂+s*b.c₂,a.c₃+s*b.c₃,a.c₄+s*b.c₄⟩
def Vec.quadratic (a : Vec) (d : ℝ) : Vec := {a with c₂ := a.c₂-d}
def Vec.val (a : Vec) (t : ℝ) := a.c₀+a.c₁*t+a.c₂*t^2+a.c₃*t^3+a.c₄*t^4
def Vec.dot (a : Vec) (m : Moments) := a.c₀*m 0+a.c₁*m 1+a.c₂*m 2+a.c₃*m 3+a.c₄*m 4
def conv (a b c d e f : ℝ) : Vec :=
  ⟨a*d,a*e+b*d,a*f+b*e+c*d,b*f+c*e,c*f⟩
def vec (U a η χ β q g : ℝ) : Vec :=
  Vec.plus ⟨a+η*U^2,-3*β*U,χ,β,-2*g⟩
    (conv (-3*β*U) (2*χ) (3*β) (-3*β*U) (2*χ) (3*β)) (-q)
def slope (U χ β χ' β' g' : ℝ) : Vec :=
  Vec.plus ⟨0,-3*β'*U,χ',β',-2*g'⟩
    (conv (-3*β*U) (2*χ) (3*β) (-3*β'*U) (2*χ') (3*β')) (-1.25)

theorem Vec.plus_at (a b : Vec) (s t : ℝ) :
    (a.plus b s).val t = a.val t+s*b.val t := by
  simp only [val,plus];ring
theorem Vec.minus_at (a : Vec) (d t : ℝ) : (a.quadratic d).val t=a.val t-d*t^2 := by
  simp only [val,quadratic];ring

theorem nominal_at (U a β t : ℝ) :
    (vec U a 0.82 (-1.64*U) β 1 0).val t = nominal a β U t := by
  simp only [vec,Vec.val,Vec.plus,conv,nominal];ring

theorem active_at (U a η χ β g t : ℝ) :
    (vec U a η χ β 0.625 g).val t =
    a+η*U^2+χ*t^2+β*(t^3-3*U*t)-2*g*t^4-0.625*(2*χ*t+3*β*(t^2-U))^2 := by
  simp only [vec,Vec.val,Vec.plus,conv];ring

theorem slope_at (z d L t : ℝ) :
    (slope (u z) (Odds.Arc.χ z d L) (End.Heat.beta d L)
      (deriv (End.Heat.alpha d) L) (deriv (End.Heat.beta d) L)
      (-exp (-L)/800)).val t = Odds.Arc.jet₁ z d L t := by
  simp only [slope,Vec.val,Vec.plus,conv,Odds.Arc.jet₁,Odds.Arc.tangent,Odds.Arc.pulse];ring

theorem Vec.integral (a : Vec) (z p q h k : ℝ) :
    a.dot (Series.shift (window z p q) h k) =
    (∫ x in p..q, a.val (k*((x-z)-h))*γ x)/γ z := by
  let g := fun i : ℕ => fun x => (k*((x-z)-h))^i*γ x
  have hc := gammaCont
  have hi (t : ℝ) (i : ℕ) :
      IntervalIntegrable (fun x => t*g i x) volume p q :=
    (show Continuous (fun x => t*g i x) by unfold g;fun_prop).intervalIntegrable _ _
  have he (x : ℝ) : a.val (k*((x-z)-h))*γ x =
      a.c₀*g 0 x+a.c₁*g 1 x+a.c₂*g 2 x+a.c₃*g 3 x+a.c₄*g 4 x := by
    unfold g val;ring
  have h₁ := (hi a.c₀ 0).add (hi a.c₁ 1)
  have h₂ := h₁.add (hi a.c₂ 2)
  have h₃ := h₂.add (hi a.c₃ 3)
  simp only [he,dot,shifted]
  rw [intervalIntegral.integral_add h₃ (hi _ _),intervalIntegral.integral_add h₂ (hi _ _),
    intervalIntegral.integral_add h₁ (hi _ _),intervalIntegral.integral_add (hi _ _) (hi _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  unfold g;ring

#print axioms Vec.integral
#print axioms slope_at
end AppendixE.Fit.Compare
