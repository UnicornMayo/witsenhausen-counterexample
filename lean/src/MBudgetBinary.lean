import MBudgetBase
import MBudgetMain

/-! Two-target consequences of Lemma 4.2. The index false denotes the
constrained target. The right target has index true. No strict feasibility
is needed, even for a zero budget on the left. -/
noncomputable section
namespace MainPaper.Budget.Binary
open MeasureTheory
set_option maxHeartbeats 1800000

def pair (s t : ℝ) : Bool → ℝ
  | false => s
  | true => t

def harmonic (l h : Bool → ℝ → ℝ) (s t : ℝ) :=
  ∫ y, ((s*l false y)*(t*l true y)/(s*l false y + t*l true y)) * (h false y-h true y)^2

def prices (l h : Bool → ℝ → ℝ) (s t : ℝ) :=
  {c : ℝ | ∃ g : ℝ → ℝ, Measurable g ∧ (∀ i, Integrable (err l h i g)) ∧
    c = s*risk l h false g + t*risk l h true g}

def attainable (l h : Bool → ℝ → ℝ) (r : ℝ) :=
  {c : ℝ | ∃ g : ℝ → ℝ, Measurable g ∧ (∀ i, Integrable (err l h i g)) ∧
    risk l h false g ≤ r ∧ c = risk l h true g}

def dual (l h : Bool → ℝ → ℝ) (r : ℝ) :=
  {c : ℝ | ∃ s : ℝ, 0 ≤ s ∧ c = harmonic l h s 1 - s*r}

theorem pair_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i : Bool) :
    0 ≤ pair s t i := by
  cases i
  · exact hs
  exact ht

private theorem square {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x z : ℝ) :
    v*((v*z+u*x)/(v+u)-z)^2 + u*((v*z+u*x)/(v+u)-x)^2 =
      u*v/(u+v) * (x-z)^2 := by
  by_cases h : v+u = 0
  · have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    simp [hu',hv']
  rw [add_comm u v]
  field_simp
  ring

variable {l h : Bool → ℝ → ℝ} {s t r : ℝ}

theorem charge_eq (d : Data l h) (hs : 0 ≤ s) (ht : 0 ≤ t) (y : ℝ) :
    charge l h (pair s t) y =
      ((s*l false y)*(t*l true y)/(s*l false y + t*l true y)) * (h false y-h true y)^2 := by
  simp only [charge,mean,err,Fintype.sum_bool,pair]
  rw [← mul_assoc t (l true y),← mul_assoc s (l false y)]
  exact square (mul_nonneg hs (d.pos false y)) (mul_nonneg ht (d.pos true y)) _ _

theorem price_eq (d : Data l h) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    price l h (pair s t) = harmonic l h s t :=
  integral_congr_ae (Filter.Eventually.of_forall (charge_eq d hs ht))

theorem price_omit (l h : Bool → ℝ → ℝ) (s : ℝ) : harmonic l h s 0 = 0 := by
  simp [harmonic]

theorem price_omit_left (l h : Bool → ℝ → ℝ) (t : ℝ) : harmonic l h 0 t = 0 := by
  simp [harmonic]

theorem scale (l h : Bool → ℝ → ℝ) (s t c : ℝ) :
    harmonic l h (c*s) (c*t) = c*harmonic l h s t := by
  by_cases hc : c = 0
  · simp [hc,price_omit]
  unfold harmonic
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [mul_assoc c s,mul_assoc c t,← mul_add,
    show (c*(s*l false y))*(c*(t*l true y)) = c*(c*((s*l false y)*(t*l true y))) by ring,
    mul_div_mul_left _ _ hc,mul_div_assoc,mul_assoc c]

section Dual
variable (d : Data l h)
include d

theorem harmonic_int (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun y => ((s*l false y)*(t*l true y)/(s*l false y + t*l true y)) *
      (h false y-h true y)^2) volume :=
  (d.charge_int (pair_nonneg hs ht)).congr (Filter.Eventually.of_forall (charge_eq d hs ht))

theorem harmonic_min (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IsLeast (prices l h s t) (harmonic l h s t) := by
  have h₀ := d.price_min (pair_nonneg hs ht)
  rw [price_eq d hs ht] at h₀
  simpa only [prices,Fintype.sum_bool,pair,add_comm (t*_)] using h₀

theorem dual_bound {q : ℝ} (hq : q ∈ attainable l h r) : q ∈ upperBounds (dual l h r) := by
  obtain ⟨g,hg,hi,hr,rfl⟩ := hq
  rintro _ ⟨s,hs,rfl⟩
  have hh := (harmonic_min d hs zero_le_one).2
    (show s*risk l h false g + 1*risk l h true g ∈ prices l h s 1 from ⟨g,hg,hi,rfl⟩)
  linarith only [hh,mul_le_mul_of_nonneg_left hr hs]

theorem attainable_nonempty (hr : 0 ≤ r) : (attainable l h r).Nonempty := by
  obtain ⟨g,hg,hi,he⟩ := (harmonic_min d zero_le_one (le_refl 0)).1
  rw [price_omit,one_mul,zero_mul,add_zero] at he
  exact ⟨_,g,hg,hi,he.ge.trans hr,rfl⟩

theorem error_budget (hr : 0 ≤ r) :
    IsLeast (attainable l h r) (sSup (dual l h r)) ∧
    IsLUB (dual l h r) (sSup (dual l h r)) := by
  obtain ⟨x,hx⟩ := attainable_nonempty d hr
  have hs := isLUB_csSup (s:=dual l h r) ⟨_,0,le_rfl,rfl⟩ ⟨x,dual_bound d hx⟩
  let q := sSup (dual l h r)
  have least : q ∈ lowerBounds (attainable l h r) := fun _ h => hs.2 (dual_bound d h)
  have he : Feasible l h (pair r q) := by
    apply (d.budgets _).mpr
    intro w hw _
    have hw' : w = pair (w false) (w true) := by funext i; cases i <;> rfl
    rw [hw',price_eq d (hw false) (hw true),Fintype.sum_bool]
    change harmonic l h (w false) (w true) ≤ w true*q + w false*r
    rcases (hw true).eq_or_lt with ht|ht
    · rw [← ht,price_omit,zero_mul,zero_add]
      exact mul_nonneg (hw false) hr
    have hq : harmonic l h (w false/w true) 1 - w false/w true*r ≤ q :=
      hs.1 (show _ ∈ dual l h r from
        ⟨_,div_nonneg (hw false) ht.le,rfl⟩)
    have hb := mul_le_mul_of_nonneg_left hq ht.le
    rw [mul_sub,← scale,← mul_assoc,mul_div_cancel₀ _ ht.ne',mul_one] at hb
    linarith only [hb]
  obtain ⟨g,hg,hi⟩ := he
  have hi' := fun i => (hi i).1
  have hu : risk l h true g ∈ attainable l h r := ⟨g,hg,hi',(hi false).2,rfl⟩
  have hq : q = risk l h true g := le_antisymm (least hu) (hi true).2
  exact ⟨⟨⟨g,hg,hi',(hi false).2,hq⟩,least⟩,hs⟩

end Dual
#print axioms price_eq
#print axioms harmonic_int
#print axioms harmonic_min
#print axioms error_budget
end MainPaper.Budget.Binary
