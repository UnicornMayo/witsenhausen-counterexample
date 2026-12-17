import EOddsArcPath
import EOddsVariation
import EOddsApply
import EDenoms

/-! No exceptional points are needed on the mass segment. The
remaining input concerns only the polynomial coefficients. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

theorem congr_two {f g : ℝ → ℝ} {t a b : ℝ} (h : g =ᶠ[𝓝 t] f) (hf : Two f t a b) :
    Two g t a b := by
  refine ⟨deriv f,?_,hf.first.deriv,hf.second⟩
  obtain ⟨j,hj,_,_⟩ := hf
  filter_upwards [h.eventuallyEq_nhds,hj] with x hx hw
  rw [hw.deriv]
  exact hw.congr_of_eventuallyEq hx

theorem shift_two {f : ℝ → ℝ} {t a b : ℝ} (h : Two (fun s => f (t+s)) 0 a b) :
    Two f t a b := by
  have hs : Two (fun x => x-t) t 1 0 := by
    refine ⟨fun _ => 1,.of_forall fun x => ?_,rfl,hasDerivAt_const _ _⟩
    exact (hasDerivAt_id' x).sub_const t
  have he := hs.comp (show Two (fun s => f (t+s)) (t-t) a b from by simpa using h)
  simpa only [add_sub_cancel,mul_one,one_pow,mul_zero,add_zero] using he

variable {e : Edge} {a b c : Cuts} {F H : Primitive}

theorem exact_line (he : Physical e) (hc : e.Box c)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1)) (f : Face) (δ : Cuts) :
    ∃ r, Rank.Two (atLine (Price.objective e f) c δ) 0
      (∑ i, (flux e c F H i+fixedFirst e f c i)*δ i) r := by
  obtain ⟨r,hr⟩ := first e hc δ F H
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  exact ⟨_,congr_two (decompose he hc hf hh f δ) (hr.add (residual_two e f c δ he hc))⟩

theorem actual_gradient (he : Physical e) (hc : e.Box c)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1)) (f : Face) :
    Price.gradient (Price.objective e f) c = fun i => flux e c F H i + fixedFirst e f c i :=
  coordinate fun δ => by obtain ⟨_,hr⟩ := exact_line he hc hf hh f δ; exact hr.first

def Raw (e : Edge) (c : Cuts) (F H : Primitive) :=
  Intv.Bounds e c (margin c (B e c) F H) (score (rowZ e c F H) (rowV e c F H))

theorem raw_piece (he : Physical e) (hc : e.Box c)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1)) (f : Face) (δ : Cuts)
    (hr : Raw e c F H) : Piece e (Price.objective e f) c δ := by
  obtain ⟨hp,hu⟩ := Intv.Bounds.conclude hr he hc
  exact ⟨F,H,B e c,residual e f c δ,_,⟨hp,hu⟩,residual_two e f c δ he hc,decompose he hc hf hh f δ⟩

theorem path (he : Physical e) (ha : e.Box a) (hb : e.Box b)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1)) (f : Face)
    (hr : ∀ c, e.Box c → Raw e c F H) :
    Path e (Price.objective e f) a b (Price.gradient (Price.objective e f) a) := by
  let J := Price.objective e f
  let j := deriv (End.path G J a b)
  have h₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ k l, Two (End.path G J a b) t k l := by
    obtain ⟨r,h⟩ := exact_line he (Odds.box ha hb ht) hf hh f (velocity a b)
    rw [shift _ _ _ ht] at h
    exact ⟨_,_,shift_two h⟩
  refine ⟨j,∅,?_,?_,?_,fun t ht _ =>
    raw_piece he (Odds.box ha hb (Ioo_subset_Icc_self ht)) hf hh f _ (hr _ (Odds.box ha hb (Ioo_subset_Icc_self ht)))⟩
  · intro t ht
    obtain ⟨k,l,h⟩ := h₂ t ht
    exact h.first.differentiableAt.hasDerivAt
  · intro t ht
    obtain ⟨k,l,h⟩ := h₂ t ht
    exact h.second.continuousAt.continuousWithinAt
  obtain ⟨r,h⟩ := exact_line he ha hf hh f (velocity a b)
  have hz : cut a b 0 = a := by
    funext i
    simp only [cut,End.cut,End.coord,zero_mul,add_zero,stateLaw.inv]
  have hu := shift J a b (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  simp only [hz,zero_add] at hu
  rw [actual_gradient he ha hf hh f]
  change deriv (End.path G J a b) 0 = _
  change atLine J a (velocity a b) = End.path G J a b at hu
  rw [←hu]
  exact h.first.deriv

def Requirement := ∀ e : Edge, Physical e → ∀ c, e.Box c →
    ∀ F H, Represents F e.z e.d 1 → Represents H (-e.w) e.d (-1) → Raw e c F H

theorem paths (hr : Requirement) : Price.Paths := by
  intro e he f hv
  obtain ⟨F,hf⟩ := construct e.z e.d 1
  obtain ⟨H,hh⟩ := construct (-e.w) e.d (-1)
  exact path he (Price.witness_valid he.1 hv) he.box hf hh f
    (fun c hc => hr e he c hc F H hf hh)

#print axioms actual_gradient
#print axioms paths
end AppendixE.Odds.Arc
