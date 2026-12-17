import XMidRadius

/-! The Lipschitz estimate retains the factor two by controlling the sum
of both argument changes at once. The benchmark uses a smooth radius,
but the abstract midpoint law only needs strict convexity. -/
noncomputable section
namespace WitsExt.Radius
open Set
set_option maxHeartbeats 1500000
variable (r : WitsExt.Radius)

/-- The sum of the endpoint displacements is controlled by the larger
of twice the midpoint displacement and the spacing displacement. -/
private theorem two_ends (x y a b : ℝ) :
    |x-a/2-(y-b/2)| + |-x-a/2-(-y-b/2)| ≤ max (2*|x-y|) |a-b| := by
  have h₁ := le_max_left (2*|x-y|) |a-b|
  have h₂ := le_max_right (2*|x-y|) |a-b|
  rcases le_total 0 (x-a/2-(y-b/2)) with hp|hp <;>
    rcases le_total 0 (-x-a/2-(-y-b/2)) with hq|hq <;>
    first | rw [abs_of_nonneg hp] | rw [abs_of_nonpos hp]
  all_goals first | rw [abs_of_nonneg hq] | rw [abs_of_nonpos hq]
  all_goals linarith only [h₁,h₂,le_abs_self (x-y),neg_le_abs (x-y),
    le_abs_self (a-b),neg_le_abs (a-b)]

theorem ref_lip (x y : ℝ) : |r.ref x-r.ref y| ≤ 2*r.κ*|x-y| := by
  have h : |r.ref x-r.ref y| ≤ r.κ * max (2*|x-y|) |r.ref x-r.ref y| := by
    calc
      _ = |r.fromMid x (r.ref x)-r.fromMid y (r.ref y)| := by rw [← r.ref_eq,← r.ref_eq]
      _ ≤ _ := by
        unfold fromMid
        rw [add_sub_add_comm]
        apply (abs_add_le _ _).trans
        apply (add_le_add (r.lip _ _) (r.lip _ _)).trans
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (two_ends _ _ _ _) r.nonneg
  rcases le_or_gt |r.ref x-r.ref y| (2*|x-y|) with hs|hs
  · rw [max_eq_left hs] at h
    linarith only [h]
  · rw [max_eq_right hs.le] at h
    have hp : 0 < |r.ref x-r.ref y| := lt_of_le_of_lt (by positivity) hs
    exact False.elim ((not_lt_of_ge h) (by simpa using mul_lt_mul_of_pos_right r.small hp))

private theorem separated {x y : ℝ} (hne : x ≠ y) :
    x-r.ref x/2 ≠ y-r.ref y/2 := by
  intro he
  have h := r.ref_lip x y
  rw [show r.ref x-r.ref y=2*(x-y) by linarith,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith only [h,mul_lt_mul_of_pos_right r.small (abs_pos.mpr (sub_ne_zero.mpr hne))]

private theorem strict_jensen {x y a b : ℝ} (hne : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    r.R (a*x+b*y) < a*r.R x+b*r.R y :=
  r.strict.2 (mem_univ _) (mem_univ _) hne ha hb hab

private theorem weak {a b : ℝ} (x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    r.R (a*x+b*y) ≤ a*r.R x+b*r.R y :=
  r.strict.convexOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab

private theorem root_lt {p : ℝ → ℝ} (hc : ContractingWith r.bound p) {x y : ℝ}
    (hx : x=p x) (hy : p y < y) : x < y := by
  by_contra! h
  have he := hc.dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq,← hx,abs_of_nonneg (sub_nonneg.mpr h)] at he
  change |x-p y| ≤ r.κ * (x-y) at he
  linarith only [he,le_abs_self (x-p y),hy,mul_le_mul_of_nonneg_right r.small.le (sub_nonneg.mpr h)]

theorem ref_strict : StrictConvexOn ℝ univ r.ref := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hn a b ha hb h
  simp only [smul_eq_mul]
  apply r.root_lt (r.mid_contraction _) (r.ref_eq _)
  have hp : a * r.ref x + b * r.ref y =
      a * r.fromMid x (r.ref x) + b * r.fromMid y (r.ref y) := by
    rw [← r.ref_eq,← r.ref_eq]
  unfold fromMid at hp ⊢
  rw [show a*x+b*y-(a*r.ref x+b*r.ref y)/2 = a*(x-r.ref x/2)+b*(y-r.ref y/2) by ring,
      show -(a*x+b*y)-(a*r.ref x+b*r.ref y)/2 = a*(-x-r.ref x/2)+b*(-y-r.ref y/2) by ring]
  linarith only [r.strict_jensen (r.separated hn) ha hb h,
    r.weak (-x-r.ref x/2) (-y-r.ref y/2) ha hb h,hp]

theorem delta_strict : StrictConvexOn ℝ univ r.delta := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hn a b ha hb h
  simp only [smul_eq_mul]
  apply r.root_lt (r.start_contraction _) (r.delta_eq _)
  have hp : a*r.delta x+b*r.delta y =
      a*r.fromStart x (r.delta x)+b*r.fromStart y (r.delta y) := by
    rw [← r.delta_eq,← r.delta_eq]
  unfold fromStart at hp ⊢
  rw [show -(a*x+b*y)-(a*r.delta x+b*r.delta y) = a*(-x-r.delta x)+b*(-y-r.delta y) by ring]
  linarith only [r.strict_jensen hn ha hb h,r.weak (-x-r.delta x) (-y-r.delta y) ha hb h,hp]

theorem comparison (z d : ℝ) :
    |d-r.ref (z+d/2)| ≤ (1+r.κ)*|d-r.delta z| := by
  have h := r.ref_lip (z+d/2) (z+r.delta z/2)
  rw [r.midpoint,show z+d/2-(z+r.delta z/2)=(d-r.delta z)/2 by ring,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith only [abs_sub_le d (r.delta z) (r.ref (z+d/2)),abs_sub_comm (r.delta z) (r.ref (z+d/2)),h]

def MidpointLaw (d : ℝ → ℝ) : Prop :=
  ∀ z, d ((z+r.succ z)/2) = r.succ z - z

theorem law : r.MidpointLaw r.ref := by
  intro z
  unfold succ
  rw [show (z+(z+r.delta z))/2=z+r.delta z/2 by ring, r.midpoint]
  ring

theorem law_unique {d : ℝ → ℝ} (h : r.MidpointLaw d) : d = r.ref := by
  funext m
  obtain ⟨z,rfl⟩ := r.onto m
  have hh := (h z).trans (r.law z).symm
  rw [show (z+r.succ z)/2 = z+r.delta z/2 by unfold succ; ring] at hh
  exact hh

theorem spacing_law : (∃! d : ℝ → ℝ, r.MidpointLaw d) ∧
    (∀ m, r.ref (-m) = r.ref m) ∧ StrictConvexOn ℝ univ r.ref ∧
    (∀ x y, |r.ref x-r.ref y| ≤ 2*r.κ*|x-y|) :=
  ⟨⟨r.ref,r.law,fun _ h => r.law_unique h⟩,r.even,r.ref_strict,r.ref_lip⟩

#print axioms spacing_law
#print axioms comparison
#print axioms delta_strict
end WitsExt.Radius
