import EFinalPair

noncomputable section
namespace AppendixE
open Real MeasureTheory AppendixD Ref
set_option maxHeartbeats 2800000
variable {a : Accounting} {S g : ℝ → ℝ} {p q m z J : ℝ} {l r : List Edge} {e : Edge}

theorem Pair.terminal_rule (b : Pair) (hs : Sequence z (e::l)) (hz : 0 < e.z) :
    b.predictAt e l.isEmpty =
      if l = [] ∧ e.w-3.18 < e.q then b.pred e .terminal else b.pred e .outer := by
  cases l with
  | nil =>
    have hw : 7.30 ≤ e.w := by cases hs with | step _ ht => exact Price.empty_stop ht
    simp [predictAt, prediction,hz,hz.not_gt,hw,Edge.changeMass,sub_pos,stateLaw.strict.lt_iff_lt]
  | cons f t => simp [predictAt,hz]

theorem Accounting.Input.joint (h : a.Input S p q l r J) (hr : Observed S g m p q z l r)
    (hu : J ≤ 0.16692231009566) :
    0.65*predictionError S a.localData (retained p q l r) +
      total Edge.square (l++r) + a.moves l + a.moves r ≤ J - 0.1669091 := by
  have h₁ := hr.right.sequence
  have h₂ := hr.left.sequence
  have hp := hr.physical
  have hw : ∀ e ∈ l++r, Within e := fun e he => (hp e he).1.within
  have head := (h.compared hr).long hu (prediction_nonneg _ _ _) (fun e _ => a.motion_pos e) hw
  have hb := (recover hr.start h₁ h₂ (fun e he => head e (List.mem_append.mpr (.inl he)))
    (fun e he => head e (List.mem_append.mpr (.inr he)))).2
  have hc := cost_split hw head (fun _ => 0)
  simp only [add_zero] at hc
  have hall (s : List Edge) (hs : ∀ e ∈ s, e ∈ l++r) :=
    Accounting.list_bound (a:=a) s (fun e he => hp e (hs e he))
      (fun e he => h.tests e (hs e he)) (fun e he => h.moments e (hs e he))
  have hv := h.localCost
  rw [total_append a.raw] at hv
  rw [total_append (Edge.cost _)] at hc
  linarith only [hv,h.left,h.right,common_prediction h.active h.integrable,hb,hc,
    hall l (fun _ he => List.mem_append.mpr (.inl he)),
    hall r (fun _ he => List.mem_append.mpr (.inr he))]

def FirstSwitch (a : Accounting) (l : List Edge) :=
  ∃ e t, l = e::t ∧ |e.q-(a.pair e).predictAt e t.isEmpty 1| < 0.165

theorem firstSwitch_of_moves (hi : Incident z l) (hz : z ≤ 3.75) (hp : ∀ e ∈ l, Physical e)
    (hm : a.moves l ≤ 0.16692231009566 - 0.1669091) : FirstSwitch a l := by
  obtain ⟨e,t,rfl,hz',hd,_⟩ := hi
  have he := hp e List.mem_cons_self
  have hs := motion_near he (Pair.insideAt he (a.pair e) t.isEmpty) (hz'.le.trans hz) hd
  rw [Accounting.moves] at hm
  refine ⟨e,t,rfl,lt_of_not_ge fun hh => ?_⟩
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.165) hh 2
  rw [sq_abs] at hv
  linarith only [hs,hm,a.moves_pos t,
    mul_le_mul at_incident hv (by norm_num) (AppendixD.Force.gamma_pos _).le]

#print axioms Pair.terminal_rule
#print axioms Accounting.Input.joint
#print axioms firstSwitch_of_moves
end AppendixE
