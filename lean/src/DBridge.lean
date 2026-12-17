import DBranch
import DSlope
import DEnergy
import DFailed

/-! The canonical branch is a representative on the closed interval.
At either endpoint the actual sender is free to choose a different minimizer. -/
noncomputable section
namespace AppendixD
open AppendixA Set MeasureTheory
set_option maxHeartbeats 1500000
variable {S g : ℝ → ℝ} {y m n L U x s t u v : ℝ}

structure Response (S g : ℝ → ℝ) : Prop where
  fit : Bayes.Fitted Bayes.source S g
  best : ∀ x, Minimum g x (S x)
  analytic : analyticRisk g
  refit : ∀ a b, a < b → ∃ g₀, Bayes.Fitted (Bayes.group a b) S g₀

structure Segment (S g : ℝ → ℝ) (y L U : ℝ) : Prop extends Arc g y L U where
  agrees : EqOn S (branch g y) (Ioo L U)
  radii : y-L ≤ 4.40 ∧ U-y ≤ 4.40
  length : U-L ≤ 8.76

def rate (g : ℝ → ℝ) (y : ℝ) (x : ℝ) := speed g (branch g y x)

theorem Segment.model (h : Segment S g y L U) (ha : analyticRisk g) :
    Bayes.Short S g (branch g y) (rate g y) L U y := by
  refine ⟨h.left.trans h.right,⟨h.left.le,h.right.le⟩,h.radii,h.length,h.agrees,
    h.strict.monotoneOn,fun _ hx => (h.derivative ha hx).hasDerivWithinAt,?_,?_,h.center.low,
    fun _ hx => (h.short _ hx).low.le, fun _ hx => (h.short _ hx).shift⟩
  · have hd : rate g y =ᶠ[Filter.principal (Icc L U)] deriv (branch g y) :=
      Filter.eventually_principal.mpr fun _ hx => (h.derivative ha hx).deriv.symm
    exact ((h.analytic ha).deriv.continuousOn).congr (Filter.eventually_principal.mp hd)
  intro z hz
  linarith only [((h.short z hz).best.first h.est)]

def Isolated (S g : ℝ → ℝ) (y L U : ℝ) :=
  Bayes.Separated S L U (branch g y L) (branch g y U) 3.60 4.75

theorem isolate (hl : ∀ x, x < L → S x ≤ branch g y L - 4.75)
    (hr : ∀ x, U < x → branch g y U + 3.60 ≤ S x) : Isolated S g y L U := by
  refine ⟨Or.inl ⟨by norm_num,by norm_num⟩,?_⟩
  filter_upwards [ae_restrict_mem (μ:=Bayes.source) measurableSet_Icc.compl] with x hx
  rcases lt_or_ge x L with h|h
  · exact Or.inr (hl x h)
  exact Or.inl (hr x (lt_of_not_ge (fun hu => hx ⟨h,hu⟩)))

theorem Segment.tight (h : Segment S g y L U) (hS : Response S g)
    (hg : Isolated S g y L U) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 0.041+0.033*risk g y ∧
      ∀ x ∈ Icc L U, |branch g y x-y| ≤ p*|x-y| ∧ rate g y x ≤ p := by
  obtain ⟨g₀,h₀⟩ := hS.refit L U (h.left.trans h.right)
  exact Bayes.slope_bound (h.model hS.analytic) hS.fit h₀ hg

theorem Segment.action (h : Segment S g y L U) (hS : Response S g)
    (hg : Isolated S g y L U) :
    Bayes.actionVar S L U ≤ (0.041+0.033*risk g y)^2*Bayes.stateVar L U := by
  obtain ⟨g₀,h₀⟩ := hS.refit L U (h.left.trans h.right)
  exact Bayes.action_bound (h.model hS.analytic) hS.fit h₀ hg

/-- Data passed from an incoming switch to the exterior induction. -/
structure Incoming (S g : ℝ → ℝ) (y L : ℝ) : Prop where
  acc : Accurate g y
  range : 7.50 < y ∧ y ≤ 25.22
  span : 2.08 ≤ y-L ∧ y-L ≤ 4.35
  start : Short g y L (branch g y L)
  inside : ∀ x ∈ Ioo L y, Short g y x (S x)
  earlier : ∀ x, x < L → S x ≤ branch g y L-4.88
  small : y ≤ 10.90 → 2.70 ≤ y-L ∧ risk g y ≤ 0.11

theorem Incoming.segment (h : Incoming S g y L) (hS : Response S g)
    (hd : Departure g y U s t) : Segment S g y L U := by
  have hl : L < y := by linarith [h.span.1]
  have hr : y < U := by linarith [hd.lower]
  have hb (x : ℝ) (hx : x ∈ Ioo L U) : Short g y x (S x) := by
    rcases lt_or_ge x y with hv|hv
    · exact h.inside x ⟨hx.1,hv⟩
    exact hd.before ⟨hv,hx.2⟩ (hS.best x)
  refine ⟨⟨hd.est,h.acc,hl,hr,?_⟩,fun x hx => ((hb x hx).value hd.est).symm,
    ⟨by linarith [h.span.2], hd.upper⟩,by linarith [hd.upper,h.span.2]⟩
  intro x hx
  rcases hx.1.eq_or_lt with rfl|ha
  · exact h.start
  rcases hx.2.eq_or_lt with rfl|he
  · rw [hd.old.value hd.est]
    exact hd.old
  rw [(hb x ⟨ha,he⟩).value hd.est]
  exact hb x ⟨ha,he⟩

theorem Incoming.bound (h : Incoming S g y L) (hg : Estimator g) :
    ∀ x, x < L → S x ≤ y-4.75 := by
  intro x hx
  have ha := h.acc.ub hg h.start.best (by linarith [h.span.1])
  linarith [h.earlier x hx]

theorem Incoming.next (h : Incoming S g y L) (hS : Response S g)
    (hd : Departure g y U s t) (hn : Eligible g y n) (hg : 5.10 < t-y)
    (hj : 4.88 < t-s) (hy : y < 17.160) : Incoming S g n U := by
  obtain ⟨hl,hu,hc⟩ := hn
  have ht := hd.continues hc hl hu
  have hx := hc.ub hd.est hd.new ht.inside.2.le
  have hw : 5.10 < n-y := by linarith
  have hr := Radii.corners (sub_nonneg.mpr ht.inside.2.le)
    (h:=n-U) (k:=U-y) (by
      have hh := (ht.fit_right hc.low le_rfl).2
      unfold Radii.fits at hh ⊢; linarith) (by linarith) (by linarith)
  have hp := Radii.corners (sub_nonneg.mpr ht.inside.1.le)
    (h:=U-y) (k:=n-U) (by
      have hh := (ht.fit_left h.acc.low le_rfl).2
      unfold Radii.fits at hh ⊢; linarith) (by linarith) (by linarith)
  have he := ht.right.value hd.est
  refine ⟨hc,⟨by linarith [h.range.1],by linarith⟩,
    ⟨by linarith [hr.1],by linarith [hp.2]⟩,?_,?_,?_,?_⟩
  · rw [he]; exact ht.right
  · exact fun x hxu => ht.after ⟨hxu.1,hxu.2.le⟩ (hS.best x)
  · intro x hxu
    rw [he]
    linarith [action_order hd.est (hS.best x) hd.old.best hxu]
  intro hsmall
  exfalso
  linarith [h.range.1]
#print axioms Segment.model
#print axioms Incoming.next
end AppendixD
