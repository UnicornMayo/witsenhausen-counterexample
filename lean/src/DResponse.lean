import DBridge
import DAnalytic
import DSlopeComplete

/-! Automatic fitted-estimator hypotheses and everywhere minimizing representatives.
The choice at a state where the original sender minimizes is left unchanged. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set MeasureTheory Bayes
set_option maxHeartbeats 1800000
variable {S T g : ℝ → ℝ}

theorem response (hs : Measurable S)
    (hm : ∀ y, g y = ∫ x, S x ∂Bayes.posterior Bayes.source S y)
    (hx : ∀ x, Minimum g x (S x)) : Response S g := by
  have hf := fitted_of_mean (ν:=source) hs hm
  exact ⟨hf,hx,analytic_of_estimator hf.regular,fun _ _ h => ⟨_,fitted_group h hs⟩⟩

theorem response_fit (hs : Measurable S) (hx : ∀ x, Minimum (fit source S) x (S x)) :
    Response S (fit source S) :=
  response hs (fun _ => rfl) hx

theorem Bayes.fit_congr {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hs : Measurable S) (ht : Measurable T) (he : S =ᵐ[ν] T) : fit ν S = fit ν T := by
  funext y
  rw [fit,fit,posterior_integral hs,posterior_integral ht,den,den]
  have hd : lk S y =ᵐ[ν] lk T y := by
    filter_upwards [he] with x hx
    rw [lk,lk,hx]
  rw [integral_congr_ae hd]
  congr 1
  exact integral_congr_ae (hd.mul he)

theorem representative (hs : Measurable S)
    (hm : ∀ y, g y = ∫ x, S x ∂posterior source S y)
    (hx : ∀ᵐ x ∂source, Minimum g x (S x)) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ T =ᵐ[source] S ∧
      (∀ x, Minimum g x (S x) → T x = S x) ∧ Response T g := by
  classical
  have hg := (fitted_of_mean hs hm).regular
  let T := fun x => if Minimum g x (S x) then S x else (minimum_exists hg x).choose
  have ht (x : ℝ) : Minimum g x (T x) := by
    unfold T
    split_ifs with h
    · exact h
    · exact (minimum_exists hg x).choose_spec
  have he (x : ℝ) (h : Minimum g x (S x)) : T x = S x := by simp [T,h]
  have ha : T =ᵐ[source] S := hx.mono he
  have hmono : StrictMono T := fun _ _ h => action_order hg (ht _) (ht _) h
  have hT := hmono.monotone.measurable
  have hf : g = fit source T := (show g = fit source S from funext hm).trans
    (fit_congr hs hT ha.symm)
  exact ⟨T,hmono,ha,he,response hT (fun y => congrFun hf y) ht⟩

theorem representative_fit (hs : Measurable S)
    (hx : ∀ᵐ x ∂source, Minimum (fit source S) x (S x)) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ T =ᵐ[source] S ∧ Response T (fit source S) := by
  obtain ⟨T,hT,ha,_,hr⟩ := representative hs (fun _ => rfl) hx
  exact ⟨T,hT,ha,hr⟩

#print axioms response
#print axioms representative
end AppendixD
