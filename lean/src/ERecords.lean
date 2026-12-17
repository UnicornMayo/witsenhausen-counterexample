import ESpaceRays
import EStability

/-! Recording the actual retained groups. The construction keeps the
sender policy and its reflected version, including the two occurrences
of the group at the origin. -/
noncomputable section
namespace AppendixE
open AppendixA AppendixB AppendixD AppendixABCD Set Space
open scoped ENNReal
set_option maxHeartbeats 2000000
variable {S T g : ℝ → ℝ} {m p q s z w : ℝ} {k : ℕ} {l r : List Edge}

theorem boundsWithin (h : Bounds p q s z w) : Within ⟨p,q,s,z,w⟩ := by
  refine ⟨⟨h.link.mean.1,h.link.mean.2.le⟩,⟨by change 5.8 ≤ w-z; linarith [h.lower],h.upper.le⟩,?_⟩
  change w-z ≤ 6.4 → z ≤ 12
  intro he
  by_contra! ht
  have ho := h.outer (by linarith)
  rw [min_eq_right ht.le] at ho
  linarith

inductive Recorded (S g : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → List Edge → Prop where
  | stop {y L U z : ℝ} (row : Exterior S g y L U z)
      (last : Last S g y U z) : Recorded S g y L U z []
  | step {y L U z n V w : ℝ} {l : List Edge}
      (row : Retained S g y L U z) (edge : Bounds L U V z w)
      (rest : Recorded S g n U V w l) : Recorded S g y L U z (⟨L,U,V,z,w⟩::l)

theorem record (h : Steps S g m p q z k) : ∃ l, Recorded S g m p q z l ∧ l.length = k := by
  induction h with
  | stop h e => exact ⟨[],.stop h e,rfl⟩
  | next h e _ ih =>
    obtain ⟨l,hl,hk⟩ := ih
    exact ⟨_,.step h e hl,by simp [hk]⟩

theorem Recorded.sequence (h : Recorded S g m p q z l) : Sequence z l := by
  induction h with
  | stop _ he => exact .stop he.mean.1
  | step _ he _ ih => exact .step (boundsWithin he) ih

theorem Recorded.row (h : Recorded S g m p q z l) : Retained S g m p q z := by
  cases h with
  | stop he _ => exact he.toRetained
  | step he _ _ => exact he

theorem Recorded.actual (h : Recorded S g m p q z l) : ∀ e ∈ l,
    Bounds e.p e.q e.s e.z e.w ∧ e.z = groupMean S e.p e.q ∧ e.w = groupMean S e.q e.s ∧
    Bayes.actionVar S e.p e.q < 0.0107 ∧ Bayes.actionVar S e.q e.s < 0.0107 := by
  induction h with
  | stop _ _ => simp
  | step hr he ht ih =>
    exact List.forall_mem_cons.mpr
      ⟨⟨he,hr.mean,ht.row.mean,hr.variance,ht.row.variance⟩,ih⟩

structure Observed (S g : ℝ → ℝ) (m p q z : ℝ) (l r : List Edge) : Prop where
  central : Interior S g m p q z
  right : Recorded S g m p q z l
  left : Recorded (reflect S) (reflect g) (-m) (-q) (-p) (-z) r
  count : l.length + r.length ∈ Icc 3 8
  start : |z| ≤ 3.75

theorem observe (h : Improved S g m) (hm : |m| < 3.50) :
    ∃ p q z l r, Observed S g m p q z l r := by
  obtain ⟨p,q,z,k,i,j,u,hc,_,_,hk,hj,hu,h₁,h₂⟩ := h
  obtain ⟨l,hl,hn⟩ := record h₁
  obtain ⟨r,hr,hd⟩ := record h₂
  exact ⟨_,_,_,_,_,hc,hl,hr,⟨by omega,by omega⟩,by
    linarith only [abs_sub_abs_le_abs_sub z m,hm,hc.shift]⟩

theorem observe_policy (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566)
    (hx : ∀ T h, Response T h → Force.Optimal T h → Exclusion T h) :
    (∃ m, NearestZero (receiver S) m) ∧ ∃ T, RegularVersion S T (receiver S) ∧
      ∀ m, NearestZero (receiver S) m →
        ∃ p q z l r, Observed T (receiver S) m p q z l r := by
  obtain ⟨h₁,T,hT,hi⟩ := Space.original hs ho hb hx
  have ht := hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (by unfold Jfail; norm_num : 0 < Jfail)).mpr (by unfold Jfail; norm_num))
  exact ⟨h₁,T,hT,fun m hm => observe (hi m hm)
    (hm.small (location_of_cost hs ht).1 hT.1.2.2.2.2.2.fit.regular)⟩

#print axioms observe_policy
end AppendixE
