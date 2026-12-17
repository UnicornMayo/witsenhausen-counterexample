import ASubstitutionLoss
import AClipped
import APrice
import ADeriv
import ACurvature
import AEqual
import ABand
import AFree
import ASite
import ALocate
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Local cost at an actual minimizing action. -/
noncomputable section
namespace AppendixA
open MeasureTheory Real Set AppendixC.Source AppendixC.Source.Book
set_option maxHeartbeats 1600000

def cost (g : ℝ → ℝ) (x s : ℝ) := (1/25)*(s-x)^2 + risk g s

def Minimum (g : ℝ → ℝ) (x s : ℝ) := ∀ v, cost g x s ≤ cost g x v

def Site (g : ℝ → ℝ) (m : ℝ) (A : Bool) (z ξ : ℝ) : Prop :=
  slope g m = 0 ∧
  if A then
    risk g m ≤ 0.11 ∧ z ∈ uIcc m 0 ∧ slope g z = -(2/25)*tilt z ∧
    |m-z| < 0.15 ∧ |m-z| ≤ 2*|tilt z|/19 ∧ risk g z ≤ 0.12 ∧ ξ = mark g z ∧
    ∀ w ∈ uIcc m z, slope g w = -(2/25)*tilt w → w = z
  else 0.11 < risk g m ∧ risk g m ≤ 0.34 ∧ z = m ∧ ξ = risk g m

variable {g : ℝ → ℝ} {x s m z ξ : ℝ} {A : Bool}

theorem type1_loss (t : ℝ) (ht : 0 < t) (hu : t ≤ 0.46) :
    Integrable (charge (coeff t) t) volume ∧ loss mask (coeff t) t ≤ 0.52*t :=
  Substitution.combined_loss ht hu

theorem Minimum.first (hs : Minimum g x s) (hg : Estimator g) :
    slope g s = -(2/25)*(s-x) := by
  have h : IsLocalMin (cost g x) s := Filter.Eventually.of_forall hs
  have hd := h.hasDerivAt_eq_zero
    (((((hasDerivAt_id' s).sub_const x).pow 2).const_mul (1/25)).add (hg.risk_diff s))
  norm_num at hd
  linarith only [hd]

theorem Minimum.identity (hs : Minimum g x s) (hg : Estimator g) :
    risk g s + (slope g s)^2/(4*(1/25)) = cost g x s := by
  rw [hs.first hg, cost]
  ring

theorem Site.displacement (hz : Site g m A z ξ) : |m-z| < 0.15 := by
  cases A <;> simp only [Site, Bool.false_eq_true, ↓reduceIte] at hz
  · rw [hz.2.2.2.1,sub_self,abs_zero]; norm_num
  · exact hz.2.2.2.2.1

theorem Site.data (hz : Site g m A z ξ) (hg : Estimator g) :
    0 ≤ ξ ∧ ξ ≤ risk g z ∧ risk g z ≤ (if A then 0.12 else 0.34) ∧
    slope g z = -(2/25)*(if A then tilt z else 0) := by
  cases A <;> simp only [Site, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · obtain ⟨he,_,hp,rfl,rfl⟩ := hz
    exact ⟨risk_nonneg _ _,le_rfl,hp,by simpa using he⟩
  · obtain ⟨_,_,_,he,_,_,hp,rfl,_⟩ := hz
    exact ⟨mark_nonneg _ _,hg.mark_le_risk _,hp,he⟩

theorem Site.near (hz : Site g m A z ξ) (hg : Estimator g)
    (hs : Minimum g x s) (hc : cost g x s < 0.48) (hn : |s-z| ≤ 2) :
    |s-z| < extent A ∧
    (if A then WA |s-z| ξ else WC |s-z| ξ) ≤
      risk g s - slope g z*(s-z) + (1/25)*|s-z|^2 := by
  have hr : risk g s < 0.48 := by unfold cost at hc; linarith [sq_nonneg (s-x)]
  cases A <;> simp only [Site, extent, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · obtain ⟨he,_,hp,rfl,rfl⟩ := hz
    have h : |s-z| < 1.8 := by
      by_contra! hh
      linarith only [hr,hp,hg.type2_error hh (by linarith)]
    have h₂ := locate_two hg.risk_diff hg.slope_diff he hp
      (fun y => (hg.curvature y (hg.int_curve y)).1) h.le
    refine ⟨by linarith only [h],?_⟩
    rw [he,WC]
    linarith only [h₂]
  · obtain ⟨he,hp,_,_,hd,_,_,rfl,_⟩ := hz
    have hm : |s-m| ≤ 2.15 := by
      rw [abs_sub_comm m z] at hd
      linarith only [abs_sub_le s z m,hn,hd]
    have h : |s-m| ≤ 1.5 := by
      by_contra! hh
      linarith only [hr,hp,hg.short_error hh.le hm]
    have h₁ := locate_one hg.risk_diff hg.slope_diff he hp
      (fun y => (hg.curvature y (hg.int_curve y)).2) h (risk_nonneg _ _)
      (by rwa [hs.identity hg])
    have hh : |s-z| < 0.46 := by linarith only [abs_sub_le s m z,h₁,hd]
    exact ⟨hh,hg.type1_price hh.le type1_loss⟩

end AppendixA

namespace WitsExt.Site
open Set AppendixA AppendixC.Source AppendixC.Source.Book

variable {g : ℝ → ℝ} {x s m z ξ : ℝ} {A : Bool}

theorem local_cost (hz : AppendixA.Site g m A z ξ) (hg : Estimator g)
    (hs : Minimum g x s) (hc : cost g x s < 0.48) (hn : |s-z| ≤ 2) :
    price A z ξ x ≤ cost g x s := by
  obtain ⟨ht,hw⟩ := hz.near hg hs hc hn
  rw [sq_abs,mul_comm (AppendixA.slope g z)] at hw
  rw [← price_eq]
  have ha : AppendixA.slope g z = -2*(benchmark A).a*(benchmark A).τ z := by
    simp only [benchmark]
    linarith only [(hz.data hg).2.2.2]
  have hp := (Data.self_below (z:=z) (x:=x) (benchmark_finite A ξ)).action
    (r:=risk g s) (u:=s-z) ha ht.le hw
  rw [add_sub_cancel] at hp
  unfold cost
  rw [sub_sq_comm s x]
  exact hp

end WitsExt.Site

namespace AppendixA
open MeasureTheory Real Set AppendixC.Source AppendixC.Source.Book
set_option maxHeartbeats 1600000
variable {g : ℝ → ℝ} {x s m z ξ : ℝ} {A : Bool}

theorem Site.local_cost (hz : Site g m A z ξ) (hg : Estimator g)
    (hs : Minimum g x s) (hc : cost g x s < 0.48) (hn : |s-z| ≤ 2) :
    price A z ξ x ≤ cost g x s :=
  WitsExt.Site.local_cost hz hg hs hc hn

theorem Site.local_bound (hz : Site g m A z ξ) (hg : Estimator g)
    (hs : Minimum g x s) (hn : |s-z| ≤ 2) :
    min 0.48 (price A z ξ x) ≤ cost g x s := by
  rcases lt_or_ge (cost g x s) 0.48 with hc|hc
  · exact (min_le_right _ _).trans (hz.local_cost hg hs hc hn)
  · exact (min_le_left _ _).trans hc
#print axioms Site.local_bound

theorem Estimator.site (hg : Estimator g) (hl : IsLocalMin (risk g) m) (hp : risk g m ≤ 0.34) :
    ∃ A z ξ, Site g m A z ξ := by
  have h := hl.hasDerivAt_eq_zero (hg.risk_diff m)
  rcases le_or_gt (risk g m) 0.11 with hh|hh
  · obtain ⟨z,hm,he,hd,hd2,hr,hu⟩ := site_type1_strong hg.risk_diff hg.slope_diff h hh
      (fun y => (hg.curvature y (hg.int_curve y)).2)
    exact ⟨true,z,mark g z,h,by simp only [↓reduceIte]; exact ⟨hh,hm,he,hd,hd2,hr,trivial,hu⟩⟩
  · exact ⟨false,m,risk g m,h,by simp only [Bool.false_eq_true,↓reduceIte]; exact ⟨hh,hp,trivial,trivial⟩⟩
#print axioms Estimator.site
end AppendixA
