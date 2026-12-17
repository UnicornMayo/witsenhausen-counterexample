import MRegretBase

/-! Recover the joint objective directly in observation coordinates. The
action law is the second marginal of the joint state-action measure.
Neither a deterministic sender nor an action moment bound is required. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory AppendixA AppendixB AppendixD AppendixD.Bayes ProbabilityTheory AppendixABCD
set_option maxHeartbeats 2200000

variable {g : ℝ → ℝ}

theorem moment_at (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) (y : ℝ) :
    Integrable (fun v => Overlap.square id g (v,y)) μ := by
  have hi : Integrable (fun v => (id v-g y)^2) (posterior μ id y) := by
    simpa only [sub_zero,pow_two] using (fitted μ measurable_id).integrable_moment y (g y) 0
  simpa only [Overlap.square,mul_comm (lk _ _ _),sub_sq_comm (id _)] using
    weighted_int measurable_id y hi

theorem posterior_square (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) (y : ℝ) :
    Overlap.loss μ id g y = Overlap.loss μ id (fit μ id) y +
      den μ id y * (g y-fit μ id y)^2 := by
  have he : Overlap.mean μ id y = fit μ id y := by
    rw [Overlap.mean,fit,posterior_integral measurable_id]
    simp only [mul_comm (lk _ _ _)]
  have hm : 0 < μ Set.univ := by simp
  rw [(Overlap.change_estimator hm measurable_id (moment_at μ (fit μ id) y) g).2,he]
  ring

def controlIntegral (P : Measure (ℝ × ℝ)) :=
  ∫⁻ p, ENNReal.ofReal ((1/25)*(p.1.2-p.1.1)^2) ∂P.prod noise

theorem joint_objective (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (hg : Measurable g) :
    jointJ P g = controlIntegral P +
      ∫⁻ y, ENNReal.ofReal (Overlap.loss (P.map Prod.snd) id g y) := by
  have : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  let f : (ℝ × ℝ) × ℝ → ENNReal := fun p => ENNReal.ofReal ((p.1.2-g (p.1.2+p.2))^2)
  let c : (ℝ × ℝ) × ℝ → ENNReal := fun p => ENNReal.ofReal ((1/25)*(p.1.2-p.1.1)^2)
  let h : (ℝ × ℝ) → ℝ → ENNReal :=
    fun p y => ENNReal.ofReal (Overlap.square id g (p.2,y))
  have hf : Measurable f := by unfold f; fun_prop
  have hc : Measurable c := by unfold c; fun_prop
  have hh : Measurable (Function.uncurry h) := by
    unfold Function.uncurry h Overlap.square lk phi
    fun_prop
  have he : jointJ P g = ∫⁻ p, c p + f p ∂P.prod noise := by
    apply lintegral_congr
    intro p
    exact ENNReal.ofReal_add (by positivity) (sq_nonneg _)
  have eq (y : ℝ) : ENNReal.ofReal (Overlap.loss (P.map Prod.snd) id g y) =
      ∫⁻ p, h p y ∂P := by
    have hm : Measurable (fun v => ENNReal.ofReal (Overlap.square id g (v,y))) := by
      unfold Overlap.square lk phi
      fun_prop
    rw [Overlap.loss,ofReal_integral_eq_lintegral_ofReal (moment_at _ _ y)
      (Filter.Eventually.of_forall fun _ => Overlap.square_nonneg _ _ _),
      lintegral_map hm measurable_snd]
  rw [he,lintegral_add_left hc,lintegral_prod f hf.aemeasurable]
  simp_rw [eq]
  rw [← lintegral_lintegral_swap hh.aemeasurable]
  congr 1
  apply lintegral_congr
  intro p
  have hp : Measurable (gaussianPDF 0 1) := by
    unfold gaussianPDF gaussianPDFReal
    fun_prop
  have hn : noise = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero _ one_ne_zero
  rw [hn,lintegral_withDensity_eq_lintegral_mul _ hp (by fun_prop),
    ← lintegral_add_left_eq_self (h p) p.2]
  apply lintegral_congr
  intro z
  have hφ : gaussianPDFReal 0 1 z = phi z := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,phi,div_eq_mul_inv]
    ring
  dsimp only [Pi.mul_apply,h,f,gaussianPDF,Overlap.square,lk,id_eq]
  rw [ENNReal.ofReal_mul (sq_nonneg _),add_sub_cancel_left,hφ,sub_sq_comm,mul_comm]

#print axioms joint_objective
#print axioms posterior_square
end MainPaper.Cross
