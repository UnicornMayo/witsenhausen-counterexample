import TiltTerms

/-!
# The active comparison survives location and mark rounding

At each x choose one branch giving the true upper support. The chosen
branch exists throughout the draw, and its price bounds the drawn minimum
even if it stops being active. The same observation is used at mesh nodes.
-/

namespace AppendixC.Source.Book
open Grid
noncomputable section

variable {I : Type*} [Fintype I] (B : Book I)

def error (i : I) (o : B.Outcome) := B.drawnZ o i - (B.A i).site

theorem gap_error (o : B.Outcome) (i j : I) :
    (B.A j).site - (B.A i).site ≤ B.drawnZ o j - B.drawnZ o i + 1/20 := by
  let D (k : B.Location) := (B.A j).draw (B.threshold k) - (B.A i).draw (B.threshold k)
  have he : B.cuts.law.avg (fun k => (D k : ℝ)) = 20 * ((B.A j).site - (B.A i).site) :=
    GridSite.gap_mean _ _ (B.centered i) (B.centered j)
  have h : B.cuts.law.avg (fun k => (D k : ℝ)) ≤ B.cuts.law.avg (fun _ => (D o.1 : ℝ)+1) :=
    B.cuts.law.mono (fun k => by
      have hh : D k ≤ D o.1 + 1 := (B.A i).gap_adj (B.A j) B.threshold k o.1
      exact_mod_cast hh)
  rw [he] at h
  simp only [Law.avg, ← Finset.sum_mul, B.cuts.law.total, one_mul, D, Int.cast_sub] at h
  unfold drawnZ
  linarith only [h]

theorem low_draw {R : I → ℝ} (hR : ∀ o i, B.drawnR o i ≤ R i)
    (o : B.Outcome) (e : I × I) (he : e ∈ B.edges)
    (hl : R e.1 + R e.2 + 5/9 < (B.A e.2).site - (B.A e.1).site) :
    B.lowEdge o e := by
  have hd := B.gap_error o e.1 e.2
  rw [← B.drawn_sep o e he] at hd
  unfold lowEdge
  apply Or.inl
  exact lt_of_not_ge (fun h => hl.not_ge (high_true (hR o e.1) (hR o e.2) hd h))

theorem tilt_line (i : I) (x : ℝ) :
    ∃ k : ℝ, ∀ o : B.Outcome,
      x - B.drawnZ o i + (if (B.A i).mask then tilt (B.drawnZ o i) else 0) =
      (x - (B.A i).site + (if (B.A i).mask then tilt (B.A i).site else 0)) +
        k * (-B.error i o) := by
  obtain ⟨s, hs⟩ := tilt_affine (B.A i).n
  have hm : (B.A i).site ∈ Set.Icc ((B.A i).n/20 : ℝ) (((B.A i).n+1)/20) := by
    unfold GridSite.site
    constructor <;> linarith only [(B.A i).lo, (B.A i).hi]
  have ho (o : B.Outcome) : B.drawnZ o i ∈ Set.Icc ((B.A i).n/20 : ℝ) (((B.A i).n+1)/20) := by
    unfold drawnZ GridSite.draw rounded
    split <;> push_cast <;> constructor <;> linarith
  refine ⟨if (B.A i).mask then 1-s else 1, ?_⟩
  intro o
  unfold error
  rw [hs _ _ hm (ho o)]
  split <;> ring

private theorem posSq_mono {a b : ℝ} (hab : a ≤ b) :
    (max a 0)^2 ≤ (max b 0)^2 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) _

variable [DecidableEq I]

theorem error_cell (i : I) : Cell B.law (1/20) (B.error i) :=
  (location_error B.cuts.law (B.A i).n (B.centered i)).pair (markLaw B.τ B.hτ)

theorem mark_error (i : I) :
    B.law.avg (fun o => B.drawnM o i - B.trueMark i) = 0 :=
  mark_centered B.cuts.law B.hτ i (fun b => errMark (B.u i b))

theorem cap_support (i : I) (x : ℝ) {y : ℝ} (hy : siteCap (B.A i).site x ≤ y) :
    Support B.law (1/20) y (fun o => siteCap (B.drawnZ o i) x) := by
  apply Support.site (u := x - (B.A i).site) (v := 0) (s := 0) (k := 0)
    (t := 0) (c := 0.31) (B.error_cell i).neg (B.mark_error i) le_rfl
  · unfold siteCap at hy
    linarith only [hy]
  · intro o _
    unfold siteCap error
    ring_nf
    exact le_rfl

theorem local_support (i : I) (x t : ℝ) {y : ℝ} (ht : 0 ≤ t)
    (hy : localTerm (B.A i).mask (B.A i).site (B.trueMark i) t x ≤ y) :
    Support B.law (1/20) y (fun o =>
      localTerm (B.A i).mask (B.drawnZ o i) (B.drawnM o i) t x) := by
  obtain ⟨k, hk⟩ := B.tilt_line i x
  apply Support.local (u := x - (B.A i).site)
    (v := x - (B.A i).site + (if (B.A i).mask then tilt (B.A i).site else 0))
    (s := k) (z := B.trueMark i) (B.A i).mask (B.error_cell i).neg (B.mark_error i) ht hy
  intro o _
  unfold localTerm
  rw [← hk o, add_sub_cancel]
  rw [show x - (B.A i).site + -B.error i o = x - B.drawnZ o i by unfold error; ring]

theorem left_support (a : I) (x : ℝ) {R : I → ℝ} {y : ℝ}
    (hR : ∀ o i, B.drawnR o i ≤ R i) (hy : leftWing ((B.A a).site - R a) x ≤ y) :
    Support B.law (1/20) y (fun o => leftWing (B.drawnZ o a - B.drawnR o a) x) := by
  apply Support.wing (u := x - ((B.A a).site - R a)) (c := 0.34) (B.error_cell a).neg hy
  intro o _
  exact add_le_add_right (div_le_div_of_nonneg_right
    (posSq_mono (by unfold error; linarith only [hR o a])) (by norm_num)) _

theorem right_support (b : I) (x : ℝ) {R : I → ℝ} {y : ℝ}
    (hR : ∀ o i, B.drawnR o i ≤ R i) (hy : rightWing ((B.A b).site + R b) x ≤ y) :
    Support B.law (1/20) y (fun o => rightWing (B.drawnZ o b + B.drawnR o b) x) := by
  apply Support.wing (u := (B.A b).site + R b - x) (c := 0.34) (B.error_cell b) hy
  intro o _
  exact add_le_add_right (div_le_div_of_nonneg_right
    (posSq_mono (by unfold error; linarith only [hR o b])) (by norm_num)) _

theorem gap_support (i j : I) (x : ℝ) {R : I → ℝ} {y : ℝ}
    (hR : ∀ o k, B.drawnR o k ≤ R k)
    (hl : R i + R j + 5/9 < (B.A j).site - (B.A i).site)
    (hy : distanceTerm ((B.A i).site + R i) ((B.A j).site - R j) x ≤ y) :
    Support B.law (1/20) y (fun o =>
      distanceTerm (B.drawnZ o i + B.drawnR o i) (B.drawnZ o j - B.drawnR o j) x) := by
  have h₁ := B.error_cell i
  have h₂ := (B.error_cell j).neg
  apply Support.interval (u := (B.A i).site + R i - x)
    (v := x - ((B.A j).site - R j)) (c := 0.34) h₁ h₂ (by linarith only [hl])
    (fun o ho => (abs_le.mp (h₁.bounded o ho)).2)
    (fun o ho => (abs_le.mp (h₂.bounded o ho)).2) hy
  intro o _
  unfold distanceTerm
  have hp := interval_enlarge (l := B.drawnZ o i + R i) (r := B.drawnZ o j - R j)
    (l' := B.drawnZ o i + B.drawnR o i) (r' := B.drawnZ o j - B.drawnR o j) (x := x)
    (by linarith only [hR o i]) (by linarith only [hR o j])
  rw [show (B.A i).site + R i - x + B.error i o = B.drawnZ o i + R i - x by unfold error; ring,
    show x - ((B.A j).site - R j) + -B.error j o = x - (B.drawnZ o j - R j) by unfold error; ring]
  linarith only [hp]

/-- Select the same primitive comparison on every draw. No choice of a
measurable minimizer, or classification by the intervals containing x,
is necessary in the finite transfer. -/
theorem draw_support {a b : I} {R : I → ℝ} {x y : ℝ}
    (hR : ∀ o i, B.drawnR o i ≤ R i)
    (hy : ∃ f, B.TrueTerm a b R f ∧ f x ≤ y) :
    ∃ F : B.Outcome → ℝ → ℝ, (∀ o, B.DrawTerm a b o (F o)) ∧
      Support B.law (1/20) y (fun o => F o x) := by
  obtain ⟨_, hf, hu⟩ := hy
  cases hf with
  | cap => exact ⟨fun _ _ => 0.48, fun _ => .cap, Support.constant (by norm_num) (fun _ _ => hu)⟩
  | site i => exact ⟨_, fun _ => .site i, B.cap_support i x hu⟩
  | marked i t ht ht' => exact ⟨_, fun _ => .marked i t ht ht', B.local_support i x t ht hu⟩
  | left => exact ⟨_, fun _ => .left, B.left_support a x hR hu⟩
  | right => exact ⟨_, fun _ => .right, B.right_support b x hR hu⟩
  | gap e he hl => exact ⟨_, fun o => .gap e he (B.low_draw hR o e he hl),
      B.gap_support e.1 e.2 x hR hl hu⟩

end
end AppendixC.Source.Book

