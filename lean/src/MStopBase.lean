import MContinueMain
noncomputable section
namespace MainPaper.Stop
open MeasureTheory AppendixA AppendixD MainPaper.Continue Set
set_option maxHeartbeats 1500000

def stage (a : ℝ) (S g : ℝ → ℝ) (x : ℝ) := a*(S x-x)^2 + risk g (S x)
def affine (a p h : ℝ) (w : ℝ → ℝ) (x : ℝ) := p + w x*(h-x) - (w x)^2/(4*a)
def second (ν : Measure ℝ) (p α k h : ℝ) (S g : ℝ → ℝ) (x : ℝ) : Prop :=
  p ≤ risk g (S x) ∧ p + α*(h-S x) ≤ costB ν (S x) k / k

/-- μ is the action law on the retained interval, H is the unnormalized
state law on the continuation region. -/
structure Setup (μ ν H : Measure ℝ) (a p α k : ℝ) (S g w : ℝ → ℝ) : Prop where
  control : 0 < a
  base : 0 ≤ p
  slope : 0 < α
  mass : 0 < k
  terminal : Terminal μ ν
  action : Integrable (fun x => x^2) μ
  order : ∀ s ∈ ν.support, ∀ t ∈ (H.map S).support, s ≤ t
  sender : Measurable S
  receiver : Measurable g
  retained_finite : Overlap.joint μ id g
  tail_ctrl : Integrable (fun x => (S x-x)^2) H
  tail_finite : Overlap.joint (H.map S) id g
  weight : Measurable w
  cap : ∀ᵐ x ∂H, 0 ≤ w x ∧ w x ≤ α
  integral : (∫ x, w x ∂H) ≤ α*k

variable {μ ν H G : Measure ℝ} {a p α k : ℝ} {S g w : ℝ → ℝ}

theorem on_tail {I : Set ℝ} {q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hα : 0 < α) (hk : 0 < k)
    (ht : Terminal ((G.restrict I).map S) ν)
    (h₂ : Integrable (fun x => (S x)^2) G)
    (ho : ∀ s ∈ ν.support, ∀ t ∈ ((G.restrict (Ioi q)).map S).support, s ≤ t)
    (hS : Measurable S) (hg : Measurable g) (hj : Overlap.joint (G.map S) id g)
    (hc : Integrable (fun x => (S x-x)^2) G) (hw : Measurable w)
    (hb : ∀ᵐ x ∂G.restrict (Ioi q), 0 ≤ w x ∧ w x ≤ α)
    (hm : (∫ x in Ioi q, w x ∂G) ≤ α*k) :
    Setup ((G.restrict I).map S) ν (G.restrict (Ioi q)) a p α k S g w :=
  ⟨ha,hp,hα,hk,ht,action_sq hS h₂.restrict,ho,hS,hg,joint_of_restrict hS hj I,
    hc.restrict,joint_of_restrict hS hj _,hw,hb,hm⟩

namespace Setup
variable [IsFiniteMeasure μ] [IsFiniteMeasure H] (d : Setup μ ν H a p α k S g w)
include d

omit [IsFiniteMeasure μ] [IsFiniteMeasure H] in
theorem stage_int : Integrable (stage a S g) H := by
  have hr : Integrable (risk g) (H.map S) := d.tail_finite.risk_int
  exact (d.tail_ctrl.const_mul a).add (hr.comp_measurable d.sender)

omit [IsFiniteMeasure μ] [IsFiniteMeasure H] in
theorem stage_eq : (∫ x, stage a S g x ∂H) = common a H S g := by
  have hr : Integrable (risk g) (H.map S) := d.tail_finite.risk_int
  have hi : Integrable (fun x => risk g (S x)) H := hr.comp_measurable d.sender
  unfold stage
  rw [common,integral_map d.sender.aemeasurable hr.aestronglyMeasurable,
    integral_add (d.tail_ctrl.const_mul a) hi, integral_const_mul]

theorem tail_price :
    ∀ᵐ x ∂H, costB ν (S x) k ≤ Rplus μ g + k*risk g (S x) := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ d.terminal.le
  have he : ∀ᵐ s ∂H.map S, Integrable (one g s) := by
    have hi := d.tail_finite
    unfold Overlap.joint at hi
    filter_upwards [hi.prod_right_ae] with s hs
    rw [one_square]
    exact hs
  have hi := (retained d.terminal.full_pos d.action d.receiver d.retained_finite).1
  filter_upwards [d.terminal.tail_above d.sender d.order,
    ae_of_ae_map d.sender.aemeasurable he] with x h₁ h₂
  obtain ⟨h₃,h₄⟩ := tail_projection d.terminal d.action h₁ d.receiver hi h₂ d.mass
  exact h₃.trans h₄
end Setup
end MainPaper.Stop
