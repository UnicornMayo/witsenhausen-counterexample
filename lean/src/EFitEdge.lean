import EFitBalance
import EOddsRegions

/-! A physical edge defines two directed slots. Their sum gives precisely
the consolidated net price, with the logarithmic odds and both moments
computed under the true initial state distribution. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixD End.Ref
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
variable {e : Edge}

def pairOf (he : Physical e) : Pair :=
  ⟨mass e.p e.q,mass e.q e.s,e.d,mass_pos he.box.ordered.1,mass_pos he.box.ordered.2,
    he.1.within.gap.1,by linarith only [he.1.within.gap.2]⟩

def cap (e : Edge) : ℝ := if e.d ≤ 6.4 then 0.008 else 0.00125

theorem pair_log (he : Physical e) : (pairOf he).L = Price.logMass (G ∘ e.actual) := rfl

theorem valid (he : Physical e) : (pairOf he).Conditions (cap e) := by
  obtain ⟨h,h',_⟩ := Odds.physical he he.box
  have hm : (pairOf he).L = Odds.logRatio e.actual := rfl
  by_cases hd : e.d ≤ 6.4
  · exact .inl ⟨hd,by rw [hm];exact abs_le.mpr ⟨by linarith [h.1],(h' hd).le⟩,
      ite_eq_left hd⟩
  exact .inr ⟨le_of_not_ge hd,he.1.within.gap.2,by rw [hm];exact abs_le.mpr ⟨by linarith [h.1],h.2.le⟩,ite_eq_right hd⟩

theorem Pair.neg_L (P : Pair) : P.rev.L = -P.L := by
  simp only [L,rev,log_div P.pm.ne' P.pn.ne',log_div P.pn.ne' P.pm.ne',neg_sub]

theorem reverse_valid (he : Physical e) : (pairOf he).rev.Conditions (cap e) := by
  unfold Pair.Conditions
  rw [Pair.neg_L,abs_neg]
  exact valid he

def outgoing (he : Physical e) := Slot.edge (pairOf he) (cap e) (valid he)
def incoming (he : Physical e) := Slot.edge (pairOf he).rev (cap e) (reverse_valid he)

theorem forward_eq (he : Physical e) : (outgoing he).facing e.z = Price.forward e := rfl
theorem backward_eq (he : Physical e) :
    Price.neg ((incoming he).facing (-e.w)) = Price.backward e := by
  simp only [incoming,Slot.facing,Pair.neg_L];rfl

theorem Pair.mutual (P : Pair) : P.m*(1+exp (-P.L)) = P.m+P.n := by
  rw [L,exp_neg,exp_log (div_pos P.pm P.pn),inv_div,mul_add,mul_one,mul_div_cancel₀ _ P.pm.ne']

theorem debits (he : Physical e) :
    (outgoing he).debit e.z e.p e.q + (incoming he).debit e.w e.q e.s =
      Price.nominalPredictor.error e := by
  have hl : mass e.p e.q * (1+exp (-(pairOf he).L)) = mass e.p e.q + mass e.q e.s :=
    (pairOf he).mutual
  have hr : mass e.q e.s * (1+exp (-(pairOf he).rev.L)) = mass e.q e.s + mass e.p e.q :=
    (pairOf he).rev.mutual
  simp only [Slot.debit,Slot.correction,outgoing,incoming,
    show (pairOf he).rev.d=e.d from rfl,show (pairOf he).d=e.d from rfl,Predictor.error]
  split
  · rw [mul_left_comm (mass e.p e.q),mul_left_comm (mass e.q e.s),hl,hr]
    unfold mass;ring
  ring

theorem charges (he : Physical e) :
    (outgoing he).invoice e.z e.p e.q + (incoming he).invoice (-e.w) (-e.s) (-e.q) =
    Price.pairPrice e := by
  simp only [outgoing,incoming,Slot.invoice,Slot.delta,Pair.neg_L,pair_log,Price.pairPrice,
    Price.variableCost,Price.incident,cash,show (pairOf he).rev.d=e.d from rfl,
    show (pairOf he).d=e.d from rfl,show e.actual 0=e.p from rfl,show e.actual 1=e.q from rfl,
    show e.actual 2=e.s from rfl]
  ring

theorem price_eq (he : Physical e) :
    Price.netPrice e =
      (outgoing he).net e.z e.p e.q +
      ((incoming he).invoice (-e.w) (-e.s) (-e.q)-(incoming he).debit e.w e.q e.s) := by
  rw [Price.netPrice,←charges he,←debits he,Slot.net]
  ring

theorem final_eq (e : Edge) :
    Price.finalPrice e =
      Slot.absent.net e.w e.q e.s - 0.16691*Short.surv e.s + Price.exterior e.w e.s := by
  simp only [Price.finalPrice,Slot.net,Slot.invoice,Slot.debit,Slot.correction,cash,
    Slot.delta,mul_zero,zero_mul,sub_zero]

theorem paid_edge (he : Physical e) (M N : Law) (g : ℝ → ℝ)
    (hi : Integrable ((pairOf he).loss M N g) volume) :
    mass e.p e.q*(outgoing he).gross M + mass e.q e.s*(incoming he).gross N +
      (mass e.p e.q*M.iso + mass e.q e.s*N.iso)/2 ≤ ∫ x, (pairOf he).loss M N g x :=
  (pairOf he).adjacent M N (eta_bound _) (eta_bound _) g hi

#print axioms price_eq
#print axioms paid_edge
#print axioms final_eq
end AppendixE.Fit
