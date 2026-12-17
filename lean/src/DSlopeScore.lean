import DSlopeChannel
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The score and posterior-variance identities for a measurable sender. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 1800000
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : ℝ → ℝ}

theorem fit_center (hs : Measurable S) (y : ℝ) :
    fit ν S y - y = numerator ν S y / den ν S y := by
  let _ := post_prob (ν:=ν) hs y
  have he := posterior_integral (ν:=ν) hs y (fun x => S x-y)
  rw [integral_sub (post_1 hs y) (integrable_const y),integral_const,probReal_univ,one_smul] at he
  exact he

theorem fit_score (hs : Measurable S) (y : ℝ) :
    HasDerivAt (fit ν S) (variance ν S (fit ν S) y) y := by
  have hd : 0 < den ν S y := den_pos hs y
  have he : fit ν S = fun z => z + numerator ν S z / den ν S z := by
    funext z
    linarith only [fit_center (ν:=ν) hs z]
  have hh : (∫ x, signalD S y x ∂ν) =
      (∫ x, lk S y x*(S x-y)^2 ∂ν)-den ν S y := by
    rw [den,← integral_sub (shifted_int hs y) (lk_int hs y)]
    congr 1
    ext x
    unfold signalD
    ring
  have hf := posterior_square (ν:=ν) hs y y
  rw [posterior_integral hs,fit_center hs] at hf
  have h' := (hasDerivAt_id' y).add ((num_diff (ν:=ν) hs y).2.div (den_diff hs y) hd.ne')
  rw [he] at *
  refine h'.congr_deriv ?_
  rw [hh]
  field_simp at hf ⊢
  linarith only [hf]

theorem variance_measurable (hs : Measurable S) :
    Measurable (variance ν S (fit ν S)) := by
  have he : variance ν S (fit ν S) = deriv (fit ν S) :=
    funext fun y => (fit_score hs y).deriv.symm
  rw [he]
  exact measurable_deriv _

theorem fit_kernel (hs : Measurable S) (s z T : ℝ) :
    kernel ν S s z T = variance ν S (fit ν S) (s+z)+(fit ν S (s+z)-s)^2-T*(fit ν S (s+z)-s) := by
  let _ := post_prob (ν:=ν) hs (s+z)
  have hi : Integrable S (posterior ν S (s+z)) := post_1 hs _
  have hz : Integrable (fun x => S x-s) (posterior ν S (s+z)) := hi.sub (integrable_const _)
  have hq := post_2 (ν:=ν) hs (s+z) s
  unfold kernel
  rw [show (fun x => (S x-s)*(S x-s-T)) = fun x => (S x-s)^2-T*(S x-s) by ext x; ring,
    integral_sub hq (hz.const_mul T),posterior_square hs,integral_const_mul,
    integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rfl

#print axioms fit_score
#print axioms fit_kernel
end AppendixD.Bayes
