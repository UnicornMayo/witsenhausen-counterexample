import EJoint
import ECurvature
import EIntegrate
import EFitGauges
import EEndMiddleScalar

/-! Uniform spacing and stability, with the same sender policy in the
objective and in the mean-square error. The version T only chooses
point values at switches to record the retained groups. -/
noncomputable section
namespace AppendixE.Price
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD Set
open scoped ENNReal
set_option maxHeartbeats 3000000

theorem localCosts : LocalComparison := Fold.integrated Fit.Gauge.tail_credit

def discrepancy (S : ℝ → ℝ) (p q : ℝ) (l r : List Edge) :=
  ∫ x in retained p q l r, (S x-prediction l r x)^2 ∂Bayes.source

structure Conclusions (S : ℝ → ℝ) (p q z : ℝ) (l r : List Edge) : Prop where
  spacing : ∀ e ∈ l++r, 6.4 < e.d
  incidentR : Incident z l
  incidentL : Incident (-z) r
  switchR : FirstSwitch (values witness l r) l
  switchL : FirstSwitch (values witness l r) r
  joint : 0.65 * discrepancy S p q l r + total Edge.square (l++r) +
    (values witness l r).moves l + (values witness l r).moves r ≤
      (J S (receiver S)).toReal - 0.1669091
  predictor : Real.sqrt (discrepancy S p q l r) < 0.00451
  weight : 0.138 < total Edge.density (l++r)
  rms : Real.sqrt (total Edge.diff (l++r) / total Edge.density (l++r)) < 0.040

def Result (S : ℝ → ℝ) :=
    ENNReal.ofReal 0.1669091 ≤ J S (receiver S) ∧
    (∃ m, NearestZero (receiver S) m) ∧
    ∃ T, RegularVersion S T (receiver S) ∧ ∀ m, NearestZero (receiver S) m →
      ∃ p q z l r, Observed T (receiver S) m p q z l r ∧ Conclusions S p q z l r

variable {S T U g : ℝ → ℝ} {p q z m : ℝ} {l r : List Edge}

theorem all_conclusions (h : Hypotheses witness) (hs : Measurable S)
    (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566) : Result S := by
  obtain ⟨hl,hn,T,hv,hu⟩ := conditional h hs ho hb
  refine ⟨hl,hn,T,hv,fun m hm => ?_⟩
  obtain ⟨p,q,z,l,r,hr,h₁,h₂,_,_,ht⟩ := hu m hm
  let a := values witness l r
  have he : discrepancy S p q l r = predictionError T a.localData (retained p q l r) := by
    apply integral_congr_ae
    have hh : T =ᵐ[Bayes.source] S := hv.1.2.1
    filter_upwards [ae_restrict_of_ae hh] with x hx
    simp only [hx]
    rfl
  have hj := (budget h hs ho hb hv hm hr).joint hr
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (by norm_num)))
  have hp := prediction_nonneg T a.localData (retained p q l r)
  have hq : 0 ≤ total Edge.square (l++r) := total_nonneg fun e _ => e.square_nonneg
  have hc := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))
  have hsum : a.moves l + a.moves r ≤ 0.16692231009566 - 0.1669091 := by
    change 0.65 * predictionError T a.localData (retained p q l r) +
      total Edge.square (l++r) + a.moves l + a.moves r ≤ _ at hj
    linarith only [hp,hq,hc,hj]
  refine ⟨p,q,z,l,r,hr,ht.spacing,h₁,h₂,?_,?_,he.symm ▸ hj,?_,ht.weight,ht.rms⟩
  · exact firstSwitch_of_moves h₁ (abs_le.mp hr.start).2
      (fun e hi => hr.physical e (List.mem_append_left _ hi))
      (le_trans (le_add_of_nonneg_right (a.moves_pos r)) hsum)
  · exact firstSwitch_of_moves h₂ (by linarith only [(abs_le.mp hr.start).1])
      (fun e hi => hr.physical e (List.mem_append_right _ hi))
      (le_trans (le_add_of_nonneg_left (a.moves_pos l)) hsum)
  rw [he]
  exact ht.predictor

def EndTests := ∀ z, 7.30 ≤ z → z < 17 → End.Ref.Mid.Tests z

theorem comparison (ht : EndTests) (ha : FitTables) : Hypotheses witness :=
  ⟨End.Ref.referenceBounds,End.Ref.Mid.terminal_estimate ht,curvature,enclosure ha,localCosts⟩

theorem of_feasible (ht : EndTests) (ha : FitTables)
    (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hu : Measurable U) (hg : Measurable g)
    (hb : J U g ≤ ENNReal.ofReal 0.16692231009566) : Result S :=
  all_conclusions (comparison ht ha) hs ho ((ho U g hu hg).trans hb)

theorem lower (ht : EndTests) (ha : FitTables)
    (hs : Measurable S) (ho : Minimizes S (receiver S)) :
    ENNReal.ofReal 0.1669091 ≤ J S (receiver S) := by
  rcases _root_.le_total (J S (receiver S)) (ENNReal.ofReal 0.16692231009566) with h|h
  · exact (all_conclusions (comparison ht ha) hs ho h).1
  exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans h

#print axioms localCosts
#print axioms all_conclusions
#print axioms of_feasible
#print axioms lower
end AppendixE.Price
