import VerifiedABCD

/-! Passing from an arbitrary minimizing measurable pair to the fitted
receiver. Integrability is only needed at a fixed observation. The
comparison of policies remains valid for an infinite total risk. -/
noncomputable section
namespace AppendixE.Receiver
open MeasureTheory AppendixA AppendixB AppendixD AppendixD.Bayes ProbabilityTheory AppendixABCD
set_option maxHeartbeats 2500000
variable {S g : ℝ → ℝ}

def component (S : ℝ → ℝ) (y t : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (lk S y x*(S x-t)^2) ∂source

theorem conditional (hs : Measurable S) (y t : ℝ) :
    component S y (receiver S y) ≤ component S y t := by
  let P := posterior source S y
  have : IsProbabilityMeasure P := post_prob hs y
  have hm : Integrable S P := post_1 hs y
  have he : (∫ x, S x ∂P) = receiver S y := rfl
  have hi (v : ℝ) : Integrable (fun x => (S x-v)^2) P := by
    simpa only [sub_zero,pow_two] using (fitted_source hs).integrable_moment y v 0
  have hj (v : ℝ) : component S y v =
      ENNReal.ofReal ((∫ x, (S x-v)^2 ∂P) * den source S y) := by
    rw [show (∫ x, (S x-v)^2 ∂P) = _ from
      posterior_integral (ν:=source) hs y (fun x => (S x-v)^2),
      div_mul_cancel₀ _ (den_pos hs y).ne']
    exact (ofReal_integral_eq_lintegral_ofReal (weighted_int hs y (hi v))
      (Filter.Eventually.of_forall fun x => mul_nonneg (lk_pos _ _ _).le (sq_nonneg _))).symm
  let r := receiver S y
  have hsq : (∫ x, (S x-t)^2 ∂P) = (∫ x, (S x-r)^2 ∂P)+(t-r)^2 := by
    have hi' : Integrable (fun x => (S x-r)*(2*(r-t))) P := (hm.sub (integrable_const r)).mul_const (2*(r-t))
    have hi'' : Integrable (fun x => (S x-r)^2+(S x-r)*(2*(r-t))) P := (hi r).add hi'
    calc
      _ = ∫ x, ((S x-r)^2+(S x-r)*(2*(r-t))+(t-r)^2) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by dsimp; ring
      _ = _ := by
        rw [integral_add hi'' (integrable_const _),
          integral_add (hi r) hi',integral_mul_const,integral_sub hm (integrable_const _)]
        simp [he,r]
  rw [hj,hj,hsq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (sq_nonneg _)) (den_pos hs y).le)

def effort (S : ℝ → ℝ) :=
  ∫⁻ p, ENNReal.ofReal ((1/25)*(S p.1-p.1)^2) ∂source.prod noise

theorem objective (hs : Measurable S) (hg : Measurable g) :
    J S g = effort S + ∫⁻ y, component S y (g y) := by
  let f : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal ((S p.1-g (S p.1+p.2))^2)
  let c : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal ((1/25)*(S p.1-p.1)^2)
  let h : ℝ → ℝ → ENNReal := fun x y => ENNReal.ofReal (lk S y x*(S x-g y)^2)
  have hf : Measurable f := by unfold f; fun_prop
  have hc : Measurable c := by unfold c; fun_prop
  have hh : Measurable (Function.uncurry h) := by
    unfold Function.uncurry h lk phi
    fun_prop
  have eq : J S g = ∫⁻ p, c p + f p ∂source.prod noise := by
    apply lintegral_congr
    intro p
    exact ENNReal.ofReal_add (by positivity) (sq_nonneg _)
  rw [eq,lintegral_add_left hc,lintegral_prod f hf.aemeasurable]
  congr 1
  change _ = ∫⁻ y, ∫⁻ x, h x y ∂source
  rw [← lintegral_lintegral_swap hh.aemeasurable]
  apply lintegral_congr
  intro x
  have hp : Measurable (gaussianPDF 0 1) := by
    unfold gaussianPDF gaussianPDFReal
    fun_prop
  have hn : noise = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero _ one_ne_zero
  rw [hn,lintegral_withDensity_eq_lintegral_mul _ hp (by fun_prop),
      ← lintegral_add_left_eq_self (h x) (S x)]
  apply lintegral_congr
  intro z
  have hφ : gaussianPDFReal 0 1 z = phi z := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,phi,div_eq_mul_inv]
    ring
  dsimp only [Pi.mul_apply,h,f,gaussianPDF]
  rw [ENNReal.ofReal_mul (lk_pos _ _ _).le,lk,add_sub_cancel_left,hφ]

theorem improves (hs : Measurable S) (hg : Measurable g) :
    J S (receiver S) ≤ J S g := by
  rw [objective (g:=receiver S) hs (fitted_source hs).regular.1,objective hs hg]
  exact add_le_add_right (lintegral_mono fun y => conditional hs y (g y)) _

theorem optimal (hs : Measurable S) (hg : Measurable g) (ho : Minimizes S g) :
    Minimizes S (receiver S) ∧ J S (receiver S) = J S g := by
  have hi := improves hs hg
  exact ⟨fun U h hu hh => hi.trans (ho U h hu hh),
    hi.antisymm (ho S _ hs (fitted_source hs).regular.1)⟩

#print axioms conditional
#print axioms objective
#print axioms improves
#print axioms optimal
end AppendixE.Receiver
