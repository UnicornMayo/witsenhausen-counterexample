import MRegretBranchGap

/-! The distances from a switch to its neighboring risk centers control
the action jump. No derivative conclusion for globally optimal senders
is used here. -/
noncomputable section
namespace MainPaper.Cross
open AppendixA AppendixB AppendixD Set Filter Topology
set_option maxHeartbeats 1800000

structure CentralEdge (S g : ℝ → ℝ) (m n : ℝ) (j : Jump) : Prop where
  junction : Junction S g m n j.x
  tie : CentralTie g m n j.x j.l j.r
  left : Tendsto S (𝓝[<] j.x) (𝓝 j.l)
  right : Tendsto S (𝓝[>] j.x) (𝓝 j.r)

variable {S g : ℝ → ℝ} {m n p q U : ℝ} {j k : Jump}

theorem central_edge_of_junction (hj : Junction S g m n U) :
    ∃ j : Jump, CentralEdge S g m n j := by
  obtain ⟨s,t,h,_,hl,hr,_⟩ := hj.limits
  exact ⟨⟨U,s,t⟩,hj,h,hl,hr⟩

theorem action_cost (g : ℝ → ℝ) (x v : ℝ) :
    cost (1/25) (risk g) x v = AppendixA.cost g x v := by
  unfold cost AppendixA.cost
  ring

namespace CentralEdge
variable (hj : CentralEdge S g m n j)
include hj

theorem valid : j.Valid (1/25) (risk g) := by
  refine ⟨by linarith [hj.tie.jump_all],?_,?_⟩
  · intro v
    rw [action_cost,action_cost]
    exact hj.tie.left.best v
  · intro v
    rw [action_cost,action_cost]
    exact hj.tie.right.best v

theorem multiple : ¬ ∃! s, Minimum g j.x s := by
  intro h
  exact hj.valid.1.ne (h.unique hj.tie.left.best hj.tie.right.best)

theorem gap (hs : SharpGap g) : 6.156-7.50/76 < n-m :=
  (hs _ _ hj.junction.adjacent hj.tie.located.touch.1 hj.tie.located.touch.2).1

theorem jump (hs : SharpGap g) : 5.34 < j.size := by
  have h := hj.tie
  have l := h.located
  have hd := hj.gap hs
  obtain ⟨ha,hb,hc,he⟩ := h.radii
  unfold Jump.size
  rcases le_total (-7.50) m with hm|hm
  · have hp := l.low_left (abs_le.mpr ⟨by linarith,by linarith [l.touch.1]⟩)
    have hh := (low_jump (sub_nonneg.mpr h.inside.1.le) (h.fit_left hp (by norm_num)).2
      (by linarith) (s:=j.l-m) (t:=n-j.r) (by linarith [h.left.strong hp])
      (by linarith [h.right.shift])).1
    linarith [h.left.strong hp,h.right.shift]
  have hp := l.low_right (abs_le.mpr ⟨by linarith [l.touch.2],by linarith [l.span.2]⟩)
  have hh := (low_jump (sub_nonneg.mpr h.inside.2.le) (h.fit_right hp (by norm_num)).2
    (by linarith) (s:=n-j.r) (t:=j.l-m) (by linarith [h.right.strong hp])
    (by linarith [h.left.shift])).1
  linarith [h.right.strong hp,h.left.shift]

theorem flank (hs : SharpGap g) (hl : m ≤ 3.50) (hr : -3.50 ≤ n) : 5.67 < j.size := by
  have h := hj.tie
  have hd := (hs _ _ hj.junction.adjacent h.located.touch.1 h.located.touch.2).2 hl hr
  obtain ⟨_,hp,hq⟩ := h.located.middle (by linarith) (by linarith)
  obtain ⟨ha,hb,hc,he⟩ := h.radii
  unfold Jump.size
  linarith [h.left.strong hp,h.right.strong hq]

theorem offset (hs : SharpGap g) : 2.5 < j.x-m ∧ 2.5 < n-j.x := by
  have h := hj.tie
  have hd := hj.gap hs
  obtain ⟨hl,hr⟩ := abs_lt.mp (h.midpoint h.located.span.1.le h.located.span.2.le).1
  constructor <;> linarith

theorem distance (hk : CentralEdge S g p q k) (hs : SharpGap g) (hn : n ≤ p) :
    5 < k.x-j.x := by linarith [(hj.offset hs).2,(hk.offset hs).1]

#print axioms jump
#print axioms flank
#print axioms distance
end CentralEdge
end MainPaper.Cross
