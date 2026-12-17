import ERayIntegrals
import EFitLocal
import EEndStiffness

/-! Sum of the individual group comparisons. At the incoming edge the
previous law and the opposite slot are arbitrary. This lets both outward
inductions use the same central group without duplicating its cost. -/
noncomputable section
namespace AppendixE.Fold
open Set MeasureTheory AppendixB AppendixD Fit Price
open AppendixA hiding mass
set_option maxHeartbeats 4400000
set_option maxRecDepth 8500

variable {S g f : ℝ → ℝ} {p q z m P Z : ℝ} {l : List Edge} {a : Edge}

def runPrice : List Edge → ℝ → ℝ → ℝ → ℝ
  | [],p,q,z => Slot.absent.net z p q
  | e::t,_,_,_ => netPrice e + runPrice t e.q e.s e.w

theorem monotone (hs : Response S g) : Monotone S :=
  StrictMono.monotone (show StrictMono S from fun x y h =>
    action_order hs.fit.regular (hs.best x) (hs.best y) h)

theorem current (he : Physical a) :
    |a.w| ≤ 26 ∧ a.w-a.q ∈ Icc 1.9 4.81 ∧ a.s-a.w ∈ Icc 1.9 4.81 := by
  have hm := he.1.within.mean
  have hd := he.1.within.gap
  unfold Edge.d at hd
  exact ⟨abs_le.mpr ⟨by linarith [hm.1,hd.1],by linarith [hm.2,hd.2]⟩,
    ⟨by linarith [he.1.next],he.1.link.right.2⟩,by linarith [he.1.last],he.2.2⟩

theorem local_in (hs : Response S g) (hr : Retained S g m p q z)
    (he : Physical ⟨P,p,q,Z,z⟩) (r : Slot) (hf : Estimator f) :
    0.16691*mass p q +
      paidPart S p q (localGroup z (backward ⟨P,p,q,Z,z⟩) (r.facing z)) +
      portal (incoming he) r (-z) (-q) (-p) (displacement hs hr (-1) (by norm_num)) (reflect f) +
      portal r (incoming he) z p q (displacement hs hr 1 (by norm_num)) f ≤ costPart S f p q := by
  obtain ⟨hz,hl,hu⟩ := current he
  rw [← backward_eq he]
  exact portal_local End.Ref.referenceBounds hs hr hz hl hu (incoming he) r (.inl rfl) hf

theorem ray (hs : Response S g) (hf : Estimator f) (hr : Recorded S g m p q z l)
    (hu : ∀ e ∈ l, Physical e) (he : Physical ⟨P,p,q,Z,z⟩) (o : Slot) (M : Law) :
    0.16691*mass p (endpoint l q) + paidRun S p (endpoint l q) z l (backward ⟨P,p,q,Z,z⟩) +
      netPrice ⟨P,p,q,Z,z⟩ + runPrice l p q z ≤
      portal (outgoing he) o Z P p M f + costPart S f p (endpoint l q) := by
  induction hr generalizing P Z o M with
  | @stop y p q z row _ =>
    have hr := row.toRetained
    have ha := local_in hs hr he .absent hf
    have hb := portal_pair he o .absent M (displacement hs hr (-1) (by norm_num)) hf
    have hc := absent_lower (incoming he) z p q (displacement hs hr 1 (by norm_num)) f
      (hr.seg.left.trans hr.seg.right)
    simp only [endpoint,runPrice,paid_nil]
    simp only [Slot.facing] at ha
    dsimp only at hb
    linarith only [ha,hb,hc]
  | @step y p q z n s w l row _ rest ih =>
    have hd : Physical ⟨p,q,s,z,w⟩ := hu _ List.mem_cons_self
    have ha := local_in hs row he (outgoing hd) hf
    have hb := portal_pair he o (outgoing hd) M (displacement hs row (-1) (by norm_num)) hf
    have hc := ih (fun e h => hu e (List.mem_cons_of_mem _ h)) hd (incoming he)
      (displacement hs row 1 (by norm_num))
    have hp := (row.seg.left.trans row.seg.right).le
    have hq := (reaches rest).1.le.trans (reaches rest).2
    have hpaid := paid_split (monotone hs) ⟨p,q,s,z,w⟩ l (backward ⟨P,p,q,Z,z⟩) hp hq
    have hcost := cost_join (monotone hs) hf hp hq
    have hm : mass p (endpoint l s) = mass p q + mass q (endpoint l s) := by unfold mass;ring
    rw [forward_eq hd] at ha
    dsimp only at hb hpaid
    simp only [endpoint,runPrice]
    linarith only [ha,hb,hc,hpaid,hcost,hm]

#print axioms ray
end AppendixE.Fold
