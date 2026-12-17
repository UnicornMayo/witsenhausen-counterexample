import DRefit
import AExp

/-! Integral upper bounds by primitives. This permits signed cross terms
before the final nonnegative density is known to be integrable. -/
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Topology Set Real AppendixA
set_option maxHeartbeats 1800000

def Bound (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (P : ℝ → ℝ) (l u : ℝ), Tendsto P atBot (𝓝 l) ∧ Tendsto P atTop (𝓝 u) ∧
    u-l ≤ a ∧ ∀ x, ∃ p, HasDerivAt P p x ∧ f x ≤ p

variable {f g : ℝ → ℝ} {a b c : ℝ}

theorem Bound.mono (h : Bound f a) (le : ∀ x, g x ≤ f x) (hl : a ≤ b) : Bound g b := by
  obtain ⟨P,l,u,hp,hq,hr,hs⟩ := h
  refine ⟨P,l,u,hp,hq,hr.trans hl,fun x => ?_⟩
  obtain ⟨p,hd,he⟩ := hs x
  exact ⟨p,hd,(le x).trans he⟩

theorem Bound.add (h : Bound f a) (h' : Bound g b) :
    Bound (fun x => f x + g x) (a + b) := by
  obtain ⟨P,l,u,hp,hq,hr,hs⟩ := h
  obtain ⟨Q,L,U,ip,iq,ir,is'⟩ := h'
  refine ⟨fun x => P x + Q x,_,_,hp.add ip,hq.add iq,by linarith,fun x => ?_⟩
  obtain ⟨p,hd,he⟩ := hs x
  obtain ⟨q,id',ie⟩ := is' x
  exact ⟨_,hd.add id',add_le_add he ie⟩

theorem Bound.scale (h : Bound f a) (hc : 0 ≤ c) :
    Bound (fun x => c * f x) (c * a) := by
  obtain ⟨P,l,u,hp,hq,hr,hs⟩ := h
  refine ⟨fun x => c*P x,_,_,hp.const_mul c,hq.const_mul c,?_,fun x => ?_⟩
  · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hr hc
  obtain ⟨p,hd,he⟩ := hs x
  exact ⟨_,hd.const_mul _,mul_le_mul_of_nonneg_left he hc⟩

theorem Bound.reverse (h : Bound f a) (d : ℝ) :
    Bound (fun x => f (d-x)) a := by
  obtain ⟨P,l,u,hp,hq,hr,hs⟩ := h
  have hu : Tendsto (fun x : ℝ => d-x) atBot atTop :=
    by exact tendsto_atTop.2 (fun c => (eventually_le_atBot (d-c)).mono fun y hy => by linarith)
  have hl : Tendsto (fun x : ℝ => d-x) atTop atBot :=
    by exact tendsto_atBot.2 (fun c => (eventually_ge_atTop (d-c)).mono fun y hy => by linarith)
  refine ⟨fun x => -P (d-x),_,_,(hq.comp hu).neg,(hp.comp hl).neg,by linarith,fun x => ?_⟩
  obtain ⟨p,hd,he⟩ := hs (d-x)
  exact ⟨p,((hd.comp x ((hasDerivAt_id' x).const_sub d)).neg).congr_deriv (by ring),he⟩

theorem Bound.zero : Bound (fun _ => 0) 0 :=
  ⟨fun _ => 0,0,0,tendsto_const_nhds,tendsto_const_nhds,by norm_num,
    fun x => ⟨0,hasDerivAt_const x 0,le_rfl⟩⟩

theorem Bound.shift {P : ℝ → ℝ} (h : Bound f a)
    (hp : Tendsto P (cocompact ℝ) (𝓝 0))
    (hs : ∀ x, ∃ p, HasDerivAt P p x ∧ g x ≤ f x + p) : Bound g a := by
  obtain ⟨Q,l,u,hq,hr,ha,hx⟩ := h
  refine ⟨fun x => Q x+P x,_,_,hq.add (hp.mono_left atBot_le_cocompact),
    hr.add (hp.mono_left atTop_le_cocompact),by linarith,fun x => ?_⟩
  obtain ⟨p,hd,he⟩ := hs x
  obtain ⟨q,hi,hj⟩ := hx x
  exact ⟨_,hi.add hd,he.trans (add_le_add_left hj _)⟩

theorem prim (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem bound_integral (hc : Continuous f) (hi : Integrable f volume) (he : (∫ x, f x) ≤ a) :
    Bound f a := by
  refine ⟨fun u => ∫ t in (0:ℝ)..u, f t,-(∫ t in Iic (0:ℝ), f t),_,?_,
    intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id,?_,
    fun x => ⟨_,prim hc x,le_rfl⟩⟩
  · exact (intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn tendsto_id).neg.congr
      (fun x => (intervalIntegral.integral_symm _ _).symm)
  rw [sub_neg_eq_add,add_comm,← setIntegral_union (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi hi.integrableOn hi.integrableOn,Set.Iic_union_Ioi,setIntegral_univ]
  exact he

theorem phi_bound : Bound phi 1 :=
  bound_integral (continuous_iff_continuousAt.mpr fun x => (Free.dphi x).continuousAt)
    Tail.int_phi phi_integral.le

theorem Bound.apply (h : Bound f a) (hc : Continuous f) (hf : ∀ x, 0 ≤ f x) :
    Integrable f volume ∧ (∫ x, f x) ≤ a := by
  obtain ⟨P,l,u,hp,hq,hr,hs⟩ := h
  choose p hd he using hs
  have hm := monotone_of_hasDerivAt_nonneg
    (f:=fun x => P x - ∫ t in (0:ℝ)..x, f t) (f':=fun x => p x-f x)
    (fun x => (hd x).sub (prim hc x)) (fun x => sub_nonneg.mpr (he x))
  have hx (x : ℝ) (h : 0 ≤ x) : (∫ t in -x..x, f t) ≤ a := by
    have h₁ : l ≤ P (-x) := by
      have hP := monotone_of_hasDerivAt_nonneg hd (fun z => (hf z).trans (he z))
      exact le_of_tendsto hp (by filter_upwards [eventually_le_atBot (-x)] with y hy using hP hy)
    have h₂ : P x ≤ u := by
      have hP := monotone_of_hasDerivAt_nonneg hd (fun z => (hf z).trans (he z))
      exact ge_of_tendsto hq (by filter_upwards [eventually_ge_atTop x] with y hy using hP hy)
    have hh := hm (show -x ≤ x by linarith)
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-x) (0:ℝ) (μ:=volume)) (hc.intervalIntegrable 0 x)
    rw [intervalIntegral.integral_symm 0 (-x)] at ha
    dsimp only at hh
    linarith
  have hi : Integrable f volume := by
    apply integrable_of_intervalIntegral_norm_bounded a (fun x => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx'
    simpa only [id,Real.norm_of_nonneg (hf _)] using hx x hx'
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
    (by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx' using hx x hx')⟩

end AppendixE.Fit
