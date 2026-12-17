import EPolicy
import EEndAll
import EFitChart

/-! Lemma E.8 alone implies the full result. Both terminal tails,
the local cost comparison, the omitted groups and the mass-coordinate
curvature are proved in the imported modules. -/
noncomputable section
namespace AppendixE.Price
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD Set
open scoped ENNReal
set_option maxHeartbeats 3000000

def PairTest : Prop :=
  ∀ e : Edge, Physical e → ∀ f : Face, f.Valid e →
    let a := reference e (witness e f) f
    let g := gradient (objective e f) a
    e.Box a ∧ Denoms a g ∧
      e.base + mu e.z*e.density*(e.d-Ref.delta e.z)^2 <
        objective e f (G ∘ a) - e.bill a g

theorem test_of_tables (h : FitTables) : PairTest := by
  intro e he f hf
  obtain ⟨ha,hg,hr⟩ := enclosure h e he f hf
  exact ⟨ha,hg,Exact.comparison hf he.1 hr⟩

variable {S T U g : ℝ → ℝ} {p q z m : ℝ} {l r : List Edge}

theorem budget_of_test (h : PairTest) (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566)
    (hv : RegularVersion S T (receiver S)) (hm : NearestZero (receiver S) m)
    (hr : Observed T (receiver S) m p q z l r) :
    (values witness l r).Input T p q l r (J S (receiver S)).toReal := by
  have hp := hr.physical
  refine ⟨Filter.Eventually.of_forall (locals_active hr),
    integrable_locals hv.1.1.monotone l r p q,?_,
    tail_bound End.Ref.endEstimate hr.right.sequence (fun e he => hp e (List.mem_append.mpr (.inl he))),
    tail_bound End.Ref.endEstimate hr.left.sequence (fun e he => hp e (List.mem_append.mpr (.inr he))),
    ?_,fun e he _ => (hp e he).moments End.Ref.referenceBounds⟩
  · have he : total (values witness l r).raw (l++r) = total netPrice (l++r) := by
      unfold total
      congr 1
      apply List.map_congr_left
      intro e hh
      exact congrArg (fun t => t-nominalPredictor.error e) (actual e (hp e hh) (witness e))
    rw [he]
    exact localCosts _ _ hs ho hb hv _ _ _ _ _ _ hm hr
  intro e he
  refine valid_pair (t:=witness e) fun f hf => ?_
  obtain ⟨ha,hg,hc⟩ := h e (hp e he) f hf
  exact ⟨ha,hg,curvature e (hp e he) f hf,hc⟩

theorem via_test (h : PairTest) (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566) :
    ENNReal.ofReal 0.1669091 ≤ J S (receiver S) ∧
    (∃ m, NearestZero (receiver S) m) ∧
    ∃ T, RegularVersion S T (receiver S) ∧ ∀ m, NearestZero (receiver S) m →
      ∃ p q z l r, Observed T (receiver S) m p q z l r ∧
        Joint T p q z l r (J S (receiver S)).toReal witness := by
  obtain ⟨hm,T,hv,ha⟩ := observe_policy hs ho hb (fun _ _ h _ => Space.exclusion h)
  have hu := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))
  have hj (m : ℝ) (h₁ : NearestZero (receiver S) m) :
      ∃ p q z l r, Observed T (receiver S) m p q z l r ∧
        Joint T p q z l r (J S (receiver S)).toReal witness := by
    obtain ⟨p,q,z,l,r,hr⟩ := ha m h₁
    exact ⟨_,_,_,_,_,hr,(budget_of_test h hs ho hb hv h₁ hr).final hr hu⟩
  refine ⟨?_,hm,T,hv,hj⟩
  obtain ⟨m,h₁⟩ := hm
  obtain ⟨p,q,z,l,r,_,_,_,_,_,h₂⟩ := hj m h₁
  exact (ENNReal.ofReal_le_ofReal h₂.lower).trans ENNReal.ofReal_toReal_le

theorem from_pair_test (h : PairTest) (hs : Measurable S)
    (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566) : Result S := by
  obtain ⟨hl,hn,T,hv,hu⟩ := via_test h hs ho hb
  refine ⟨hl,hn,T,hv,fun m hm => ?_⟩
  obtain ⟨p,q,z,l,r,hr,h₁,h₂,_,_,ht⟩ := hu m hm
  let a := values witness l r
  have he : discrepancy S p q l r = predictionError T a.localData (retained p q l r) := by
    apply integral_congr_ae
    have hh : T =ᵐ[Bayes.source] S := hv.1.2.1
    filter_upwards [ae_restrict_of_ae hh] with x hx
    simp only [hx]
    rfl
  have hj := (budget_of_test h hs ho hb hv hm hr).joint hr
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

theorem feasible_of_test (h₈ : PairTest)
    (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hu : Measurable U) (hg : Measurable g)
    (hb : J U g ≤ ENNReal.ofReal 0.16692231009566) : Result S :=
  from_pair_test h₈ hs ho ((ho U g hu hg).trans hb)

theorem lower_of_test (h₈ : PairTest)
    (hs : Measurable S) (ho : Minimizes S (receiver S)) :
    ENNReal.ofReal 0.1669091 ≤ J S (receiver S) := by
  rcases _root_.le_total (J S (receiver S)) (ENNReal.ofReal 0.16692231009566) with h|h
  · exact (from_pair_test h₈ hs ho h).1
  exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans h


#print axioms test_of_tables
#print axioms feasible_of_test
#print axioms lower_of_test
end AppendixE.Price
