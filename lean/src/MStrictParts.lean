import MStrictEnergy

/-! Integration by parts in action levels on an interior rank interval.
The same formula accounts for continuous changes and the full jump
interval, without any differentiability assumption on the sender. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory MainPaper.Carry Set
set_option maxHeartbeats 1500000

variable {T B D f : ℝ → ℝ} {α β : ℝ}

private def kernel (T D f : ℝ → ℝ) (u s : ℝ) : ℝ :=
  if s ≤ T u then deriv f u * D s else 0

private theorem row (hm : MonotoneOn T U) (ha : α ∈ U) (hb : β ∈ U)
    (hc : Continuous D) (hd : ∀ s, HasDerivAt B (D s) s) {u : ℝ} (hu : u ∈ Ioc α β) :
    (∫ s in Ioc (T α) (T β), kernel T D f u s) =
      deriv f u * (B (T u) - B (T α)) := by
  have hu' := segment ha hb (Ioc_subset_Icc_self hu)
  have h₁ := hm ha hu' hu.1.le
  have h₂ := hm hu' hb hu.2
  have hs : Iic (T u) ∩ Ioc (T α) (T β) = Ioc (T α) (T u) :=
    Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans h₂⟩⟩
  have he : kernel T D f u = (Iic (T u)).indicator (fun s => deriv f u * D s) := by
    funext s
    simp only [kernel,indicator,mem_Iic]
  rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    hs,integral_const_mul,←intervalIntegral.integral_of_le h₁,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]

private theorem column (hm : MonotoneOn T U)
    (hr : ∀ u ∈ U, ContinuousWithinAt T (Ici u) u) (ha : α ∈ U) (hb : β ∈ U)
    (hf : Test (Ioo α β) f) {s : ℝ} (hs : s ∈ Ioc (T α) (T β)) :
    (∫ u in Ioc α β, kernel T D f u s) = -(f (r T s) * D s) := by
  have h₁ : α < r T s := lt_of_not_ge fun h => hs.1.not_ge ((r_le hm hr ha).mp h)
  have h₂ : r T s ≤ β := (r_le hm hr hb).mpr hs.2
  have he : Ici (r T s) ∩ Ioc α β = Icc (r T s) β :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h₁.trans_le h.1,h.2⟩⟩
  have hfβ : f β = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl β) (hf.2 h).2
  calc
    _ = ∫ u in Ioc α β, (Ici (r T s)).indicator (fun x => deriv f x * D s) u := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' := segment ha hb (Ioc_subset_Icc_self hu)
      simp only [kernel,indicator,mem_Ici,r_le hm hr hu']
    _ = _ := by
      rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
        he,integral_Icc_eq_integral_Ioc,integral_mul_const,←intervalIntegral.integral_of_le h₂,
        intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.1.differentiable one_ne_zero x)
          (hf.1.continuous_deriv_one.intervalIntegrable _ _),hfβ,zero_sub,neg_mul]

theorem parts (hm : MonotoneOn T U) (hr : ∀ u ∈ U, ContinuousWithinAt T (Ici u) u)
    (ht : Measurable T) (ha : α ∈ U) (hb : β ∈ U) (hab : α < β)
    (hf : Test (Ioo α β) f) (hc : Continuous D) (hd : ∀ s, HasDerivAt B (D s) s) :
    (∫ u in U, deriv f u * B (T u)) = -∫ s in Ioc (T α) (T β), f (r T s) * D s := by
  have hi : IntegrableOn (deriv f) (Ioc α β) := hf.1.continuous_deriv_one.integrableOn_Ioc
  have hj : IntegrableOn D (Ioc (T α) (T β)) := hc.integrableOn_Ioc
  have hK : Integrable (Function.uncurry (kernel T D f))
      ((volume.restrict (Ioc α β)).prod (volume.restrict (Ioc (T α) (T β)))) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ T p.1} :=
      measurableSet_le measurable_snd (ht.comp measurable_fst)
    have he : Function.uncurry (kernel T D f) =
        {p : ℝ × ℝ | p.2 ≤ T p.1}.indicator (fun p => deriv f p.1 * D p.2) := by
      funext p
      simp only [Function.uncurry,kernel,indicator,mem_ofPred_eq]
    rw [he]
    exact (Integrable.mul_prod hi hj).indicator hs
  have hKi : IntegrableOn (fun u => ∫ s in Ioc (T α) (T β), kernel T D f u s) (Ioc α β) :=
    hK.integral_prod_left
  have hfα : f α = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl α) (hf.2 h).1
  have hfβ : f β = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl β) (hf.2 h).2
  have hz (x : ℝ) (hx : x ∉ Ioc α β) : deriv f x * B (T x) = 0 :=
    mul_eq_zero_of_left (deriv_of_notMem_tsupport fun h => hx (Ioo_subset_Ioc_self (hf.2 h))) _
  calc
    _ = ∫ u in Ioc α β, deriv f u * B (T u) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hz x fun h => hx (segment ha hb (Ioc_subset_Icc_self h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    _ = ∫ u in Ioc α β, (∫ s in Ioc (T α) (T β), kernel T D f u s) + deriv f u * B (T α) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [row hm ha hb hc hd hu,mul_sub,sub_add_cancel]
    _ = ∫ s in Ioc (T α) (T β), ∫ u in Ioc α β, kernel T D f u s := by
      rw [integral_add hKi (hi.mul_const (B (T α))),integral_mul_const,
        ← intervalIntegral.integral_of_le (f := deriv f) hab.le,
        intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.1.differentiable one_ne_zero x)
          (hf.1.continuous_deriv_one.intervalIntegrable _ _),hfα,hfβ,sub_self,zero_mul,add_zero]
      exact integral_integral_swap (f := kernel T D f) hK
    _ = _ := by
      rw [←integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact column hm hr ha hb hf hs

#print axioms parts
end MainPaper.Strict
