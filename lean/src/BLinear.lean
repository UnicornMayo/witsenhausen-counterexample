import BBinary

/-! From the two binary tests to the radius in the continuous Bellman comparison. -/
noncomputable section
namespace AppendixB
open AppendixA
set_option maxHeartbeats 1200000

def intercept (A : Bool) (ξ : ℝ) : ℝ :=
  if A then max 1.864 (2.30-6*ξ) else 1.984-ξ

def reach (A : Bool) (ξ : ℝ) : ℝ :=
  min 5 ((intercept A ξ - 0.34) / 0.36)

theorem reach_bounds {A : Bool} {ξ : ℝ} (h : ξ ≤ 0.34) :
    3.62 ≤ reach A ξ ∧ reach A ξ ≤ 5 := by
  refine ⟨le_min (by norm_num) ?_,min_le_left _ _⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.36)]
  unfold intercept
  split
  · linarith [le_max_left (1.864:ℝ) (2.30-6*ξ)]
  linarith

variable {A : Bool} {g : ℝ → ℝ} {s z ξ : ℝ}
variable
  (h1 : ∀ {d : ℝ}, 2 ≤ |d| → min 0.82 (1.984 - 0.36*|d|) < pair (fun _ => 1) d)
  (h6 : ∀ {d : ℝ}, 3.75 ≤ |d| → 2.30-0.36*|d| < pair (fun y => 6*mask y) d)

include h1 h6

/-- Below the cap on projected risk, the full-risk test is linear.
For Type 1 sites it also forces the distance into the range of the weighted test. -/
theorem project_linear_of (hg : Estimator g)
    (he : risk g z ≤ if A then 0.12 else 0.34)
    (hξ : ξ = if A then mark g z else risk g z)
    (h : 2 ≤ |s-z|) (hs : risk (project s z g) s < 0.48) :
    intercept A ξ - 0.36*|s-z| < risk (project s z g) s := by
  have hu : risk g z ≤ 0.34 := by split at he <;> linarith
  have h₀ := (h1 h).trans_le (pair_le_project hg z s)
  have hf := (min_lt_iff.mp h₀).resolve_left (by linarith)
  cases A
  · simp only [Bool.false_eq_true,ite_false,intercept] at he hξ ⊢
    linarith
  simp only [ite_true,intercept] at he hξ ⊢
  have hd : 3.75 ≤ |s-z| := by linarith
  have hw := (h6 hd).trans_le (pair_le_project_mark hg z s)
  rw [sub_lt_iff_lt_add,max_lt_iff]
  constructor <;> linarith

theorem project_clipped_of (hg : Estimator g)
    (he : risk g z ≤ if A then 0.12 else 0.34)
    (hξ : ξ = if A then mark g z else risk g z)
    (h : 2 ≤ |s-z|) :
    min 0.48 (intercept A ξ - 0.36*|s-z|) ≤ risk (project s z g) s := by
  rcases lt_or_ge (risk (project s z g) s) 0.48 with hs|hs
  · exact (min_le_right _ _).trans (project_linear_of h1 h6 hg he hξ h hs).le
  exact (min_le_left _ _).trans hs

theorem project_wall_of (hg : Estimator g)
    (he : risk g z ≤ if A then 0.12 else 0.34)
    (hξ : ξ = if A then mark g z else risk g z)
    (h : 2 ≤ |s-z|) (hs : risk g s < 0.48) :
    0.34 + 0.36*(reach A ξ - |s-z|) ≤ risk (project s z g) s := by
  have hl := project_linear_of h1 h6 hg he hξ h ((project_le hg s z).trans_lt hs)
  have hr : reach A ξ ≤ (intercept A ξ - 0.34)/0.36 := min_le_right _ _
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.36)] at hr
  linarith

#print axioms project_wall_of
#print axioms project_clipped_of
end AppendixB
