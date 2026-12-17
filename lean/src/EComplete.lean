import EControls
import ERaw

/-! From explicit comparison formulas to the claims at every minimizer.
Only the statements in 'Hypotheses' remain as inputs from the analytic
comparison. The feasibility and minimizer assumptions are separate. -/
noncomputable section
namespace AppendixE.Price
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD Set End.Ref
open scoped ENNReal
set_option maxHeartbeats 2400000

def exterior (z Q : ℝ) :=
  if z < 17 then
    let H := 5.145+0.052*z+(0.277+0.0008*z)*(Q-z)
    (∫ x in Ici Q, min (0.17+0.04*max (H-(x-z)) 0 ^ 2)
      (0.04*max (7.93-(x-z)) 0 ^ 2) ∂Bayes.source)-0.000036*Short.surv Q
  else
    let T := 7.695+0.23*(Q-z-3.50)-0.21/0.16
    0.21*(∫ x in Ici Q, max (T-(x-z)) 0 ∂Bayes.source)

def finalPrice (e : Edge) :=
  potential e.w + strip e.w e.q e.s +
  (∫ x in e.q..e.s, δ e.w x*γ x) - 0.16691*Short.surv e.s + exterior e.w e.s

def tailPrice : List Edge → ℝ
  | [] => 0
  | [e] => finalPrice e
  | _::f::t => tailPrice (f::t)

def available (l : List Edge) := tailPrice l - lastCharge l
def netPrice (e : Edge) := pairPrice e - nominalPredictor.error e

def EndEstimate :=
  ∀ e : Edge, Physical e → 7.30 ≤ e.w → -1.46/1000000 ≤ finalPrice e

def LocalComparison :=
  ∀ (S T : ℝ → ℝ), Measurable S → Minimizes S (receiver S) →
  J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566 → RegularVersion S T (receiver S) →
  ∀ m p q z l r, NearestZero (receiver S) m → Observed T (receiver S) m p q z l r →
    0.16691 + controlSavings T (locals l r) (retained p q l r) + total netPrice (l++r) +
      available l + available r ≤ (J S (receiver S)).toReal

def Segments (W : Edge → Face → ℝ) :=
  ∀ e : Edge, Physical e → ∀ f : Face, f.Valid e →
    End.Directional G γ (objective e f) (reference e (W e f) f) e.actual
      ((pair e (W e)).gradient f) Λ

def Enclosures (W : Edge → Face → ℝ) :=
  ∀ e : Edge, Physical e → ∀ f : Face, f.Valid e →
    let a := reference e (W e f) f
    let g := gradient (objective e f) a
    e.Box a ∧ Denoms a g ∧ Exact.enclosed f e ((objective e f (G ∘ a) - e.bill a g)/e.density)

structure Hypotheses (W : Edge → Face → ℝ) : Prop where
  reference : nominalPredictor.ReferenceBounds
  terminal : EndEstimate
  massCurvature : Segments W
  polynomials : Enclosures W
  integrated : LocalComparison

def values (W : Edge → Face → ℝ) (l r : List Edge) : Accounting :=
  ⟨fun e => pair e (W e),nominalPredictor,locals l r,available l,available r⟩
def paidMotion (W : Edge → Face → ℝ) (e : Edge) :=
  e.motion ((pair e (W e)).prediction e)

def Joint (S : ℝ → ℝ) (p q z : ℝ) (l r : List Edge) (J : ℝ) (W : Edge → Face → ℝ) :=
  Incident z l ∧ Incident (-z) r ∧ IncidentSwitch (values W l r) l ∧
  IncidentSwitch (values W l r) r ∧
  Stable J (∫ x in retained p q l r, (S x-prediction l r x)^2 ∂Bayes.source)
    (paidMotion W) (l++r)

variable {W : Edge → Face → ℝ} {S T g : ℝ → ℝ} {p q z m : ℝ} {l r : List Edge}

theorem empty_stop (hs : Sequence z []) : 7.30 ≤ z := by
  cases hs with
  | stop hw => exact hw

theorem tail_bound (he : EndEstimate) (hs : Sequence z l) (hp : ∀ e ∈ l, Physical e) :
    -(1.46/1000000)-lastCharge l ≤ available l := by
  unfold available
  apply sub_le_sub_right
  induction hs with
  | stop _ => norm_num [tailPrice]
  | @step e t _ ht ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp hp
    cases t with
    | nil =>
      rw [tailPrice]
      linarith only [he e h₁ (empty_stop ht)]
    | cons a t => rw [tailPrice]; exact ih h₂

theorem budget (h : Hypotheses W) (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566)
    (hv : RegularVersion S T (receiver S)) (hm : NearestZero (receiver S) m)
    (hr : Observed T (receiver S) m p q z l r) :
    (values W l r).Input T p q l r (J S (receiver S)).toReal := by
  have hp := hr.physical
  refine ⟨Filter.Eventually.of_forall (locals_active hr),
    integrable_locals hv.1.1.monotone l r p q,?_,
    tail_bound h.terminal hr.right.sequence (fun e he => hp e (List.mem_append.mpr (.inl he))),
    tail_bound h.terminal hr.left.sequence (fun e he => hp e (List.mem_append.mpr (.inr he))),
    ?_,fun e he _ => (hp e he).moments h.reference⟩
  · have he : total (values W l r).raw (l++r) = total netPrice (l++r) := by
      unfold total
      congr 1
      apply List.map_congr_left
      intro e hh
      exact congrArg (fun t => t-nominalPredictor.error e) (actual e (hp e hh) (W e))
    rw [he]
    exact h.integrated _ _ hs ho hb hv _ _ _ _ _ _ hm hr
  intro e he
  refine valid_pair (t:=W e) fun f hf => ?_
  obtain ⟨ha,hg,hc⟩ := h.polynomials e (hp e he) f hf
  exact ⟨ha,hg,h.massCurvature e (hp e he) f hf,Exact.comparison hf (hp e he).1 hc⟩

theorem conditional (h : Hypotheses W) (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566) :
    ENNReal.ofReal 0.1669091 ≤ J S (receiver S) ∧
    (∃ m, NearestZero (receiver S) m) ∧
    ∃ T, RegularVersion S T (receiver S) ∧ ∀ m, NearestZero (receiver S) m →
      ∃ p q z l r, Observed T (receiver S) m p q z l r ∧
        Joint T p q z l r (J S (receiver S)).toReal W := by
  obtain ⟨hm,T,hv,ha⟩ := observe_policy hs ho hb (fun _ _ h _ => Space.exclusion h)
  have hu := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))
  have hj (m : ℝ) (h₁ : NearestZero (receiver S) m) :
      ∃ p q z l r, Observed T (receiver S) m p q z l r ∧
        Joint T p q z l r (J S (receiver S)).toReal W := by
    obtain ⟨p,q,z,l,r,hr⟩ := ha m h₁
    exact ⟨_,_,_,_,_,hr,(budget h hs ho hb hv h₁ hr).final hr hu⟩
  refine ⟨?_,hm,T,hv,hj⟩
  obtain ⟨m,h₁⟩ := hm
  obtain ⟨p,q,z,l,r,_,_,_,_,_,h₂⟩ := hj m h₁
  exact (ENNReal.ofReal_le_ofReal h₂.lower).trans ENNReal.ofReal_toReal_le

#print axioms conditional
end AppendixE.Price
