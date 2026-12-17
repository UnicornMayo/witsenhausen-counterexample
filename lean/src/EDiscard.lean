import ECenter

/-! Reduce the full local comparison to one oriented exterior
inequality. It is invoked only at the last edge of each ray. -/
noncomputable section
namespace AppendixE.Fold
open Set MeasureTheory AppendixD Fit Price
open AppendixA hiding mass
set_option maxHeartbeats 3000000
set_option maxRecDepth 8400

variable {S g T : ℝ → ℝ} {p q z m : ℝ} {l r : List Edge}

def tailCost (S g : ℝ → ℝ) (q : ℝ) := ∫ x in Ici q, cost g x (S x) ∂Bayes.source

def TailCredit : Prop :=
  ∀ (S g : ℝ → ℝ) (e : Edge) (m : ℝ), Response S g → Force.Optimal S g →
    Physical e → Exterior S g m e.q e.s e.w → Last S g m e.s e.w →
    exterior e.w e.s - e.hinge ≤ tailCost S g e.s + share S g e.q e.s

theorem finish (h : TailCredit) (hs : Response S g) (ho : Force.Optimal S g)
    (hr : Recorded S g m p q z l) (hu : ∀ e ∈ l, Physical e) (hl : l ≠ []) :
    out l q z - lastCharge l ≤ tailCost S g (endpoint l q) +
      share S g (endStart l p) (endpoint l q) := by
  induction hr with
  | stop _ _ => exact (hl rfl).elim
  | @step m p q z n s w t _ _ rest ih =>
    cases t with
    | nil =>
      obtain ⟨y,he,ha⟩ := (ends rest).2.2
      exact h S g _ y hs ho (hu _ List.mem_cons_self) he ha
    | cons a u =>
      exact ih (fun e he => hu e (List.mem_cons_of_mem _ he)) (List.cons_ne_nil _ _)

local instance : Bayes.source.IsNegInvariant := ⟨mirror_source.map_eq⟩

theorem total_cost (ho : Force.Optimal S g) (hp : -p ≤ q) :
    tailCost (reflect S) (reflect g) p + costPart S g (-p) q + tailCost S g q =
      ∫ x, cost g x (S x) ∂Bayes.source := by
  let F := fun x => cost g x (S x)
  have ha : Bayes.source ≪ volume := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num)
  have hf : tailCost (reflect S) (reflect g) p = ∫ x in Iic (-p), F x ∂Bayes.source := by
    unfold tailCost
    simp_rw [mirror_cost]
    rw [←integral_indicator measurableSet_Ici,←integral_indicator measurableSet_Iic,
      ←integral_neg_eq_self ((Iic (-p)).indicator _) Bayes.source]
    exact integral_congr_ae (.of_forall fun x => by simp [Set.indicator,F])
  have hc : costPart S g (-p) q = ∫ x in Ioc (-p) q, F x ∂Bayes.source :=
    (setIntegral_congr_set (Ioc_ae_eq_Icc.filter_mono ha.ae_le)).symm
  have hd : tailCost S g q = ∫ x in (Iic q)ᶜ, F x ∂Bayes.source := by
    rw [compl_Iic]
    exact (setIntegral_congr_set (Ioi_ae_eq_Ici.filter_mono ha.ae_le)).symm
  have hi : Integrable F Bayes.source := ho.finite
  rw [hf,hc,hd,← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hi.integrableOn hi.integrableOn,Iic_union_Ioc_eq_Iic hp,integral_add_compl measurableSet_Iic hi]

theorem policy (hs : Measurable S) (hv : RegularVersion S T g) :
    (∫ x, cost g x (T x) ∂Bayes.source) = (J S g).toReal := by
  obtain ⟨_,he,_,_,ho,hr⟩ := hv.1
  have h : (fun x => cost g x (T x)) =ᵐ[Bayes.source] fun x => cost g x (S x) :=
    he.mono fun x hx => congrArg (cost g x) hx
  have hg := hr.fit.regular
  rw [evaluate hs hg.1 (.of_forall fun _ => hg.int_risk _) (ho.finite.congr h),
    ENNReal.toReal_ofReal,integral_congr_ae h]
  exact integral_nonneg fun x => add_nonneg (mul_nonneg (by norm_num) (sq_nonneg (S x-x)))
    (risk_nonneg g (S x))

#print axioms total_cost
#print axioms finish
#print axioms policy
end AppendixE.Fold
