import TiltWitness
import Consequences

/-! The observed crossing for every physical site gap meeting a tested
window. The orientation is fixed before drawing, including at zero. -/
namespace AppendixC.Source
open Grid Finset
noncomputable section

theorem GridSite.draw_le_grid (A : GridSite) {k : ℤ} (h : A.site ≤ (k:ℝ)/20)
    {z : ℝ} (hz : 0 ≤ z) : A.draw z ≤ k := by
  unfold GridSite.site at h
  unfold GridSite.draw rounded
  split
  · rename_i ha
    have hh : (A.n:ℝ) < k := by linarith only [h, ha, hz]
    have h' : A.n < k := by exact_mod_cast hh
    omega
  · have hh : (A.n:ℝ) ≤ k := by linarith only [h, A.lo]
    simpa using (show A.n ≤ k by exact_mod_cast hh)

theorem GridSite.draw_ge_grid (A : GridSite) {k : ℤ} (h : (k:ℝ)/20 ≤ A.site)
    (z : ℝ) : k ≤ A.draw z := by
  unfold GridSite.site at h
  have hh : (k:ℝ) < (A.n:ℝ)+1 := by linarith only [h, A.hi]
  have h' : k < A.n+1 := by exact_mod_cast hh
  unfold GridSite.draw rounded
  split <;> omega

namespace Book

variable {I : Type*} [Fintype I] (B : Book I)

def orientL (e : I × I) (o : B.Outcome) :=
  if 0 ≤ (B.A e.2).site then B.vertex o e.1 else mirror (B.vertex o e.2)

def orientR (e : I × I) (o : B.Outcome) :=
  if 0 ≤ (B.A e.2).site then mirror (B.vertex o e.2) else B.vertex o e.1

theorem oriented_sep (e : I × I) (o : B.Outcome) :
    Grid.sep (B.orientL e o) (B.orientR e o) =
      Grid.sep (B.vertex o e.1) (mirror (B.vertex o e.2)) := by
  unfold orientL orientR
  split
  · rfl
  · exact sep_symm _ _

theorem orient_left (e : I × I) {k : ℕ}
    (hL : (B.A e.1).site ≤ (k:ℝ)/20)
    (hR : -(k:ℝ)/20 ≤ (B.A e.2).site) (o : B.Outcome) :
    (B.orientL e o).1.val ≤ 480+k := by
  unfold orientL
  split
  · have hh := (B.A e.1).draw_le_grid (k := k) (by simpa using hL) (B.nonneg o.1)
    simp only [vertex, GridSite.v]
    omega
  · have hh := (B.A e.2).draw_ge_grid (k := -(k:ℤ)) (by simpa using hR) (B.threshold o.1)
    simp only [mirror, vertex, GridSite.v]
    omega

theorem orient_right (e : I × I) (he : e ∈ B.edges) (o : B.Outcome) :
    (B.orientR e o).1.val ≤ 480 := by
  unfold orientR
  split
  · rename_i h
    have hh := (B.A e.2).draw_ge_grid (k := 0) (by simpa using h) (B.threshold o.1)
    simp only [mirror, vertex, GridSite.v]
    omega
  · rename_i h
    have hh := (B.A e.1).draw_le_grid (k := 0)
      (by norm_num; linarith only [B.sep e he, h]) (B.nonneg o.1)
    simp only [vertex, GridSite.v]
    omega

theorem sep_draw_eq (e : I × I) (he : e ∈ B.edges) (o : B.Outcome) :
    (Grid.sep (B.orientL e o) (B.orientR e o) : ℤ) =
      (B.A e.2).draw (B.threshold o.1) - (B.A e.1).draw (B.threshold o.1) := by
  rw [B.oriented_sep]
  have hg := GridSite.gap_mean _ _ (B.centered e.1) (B.centered e.2)
  have h₁ := admissible B.cuts.law hg ((B.A e.1).gap_adj (B.A e.2) B.threshold)
    (k := 72) (by norm_num; linarith only [B.sep e he]) o.1
  exact GridSite.sep_eq _ _ _ _ _ (B.nonneg o.1) (by omega)

variable [DecidableEq I]

theorem sep_avg (e : I × I) (he : e ∈ B.edges) :
    B.law.avg (fun o => (Grid.sep (B.orientL e o) (B.orientR e o) : ℝ)) =
      20 * ((B.A e.2).site - (B.A e.1).site) := by
  let gap (i : B.Location) := ((B.A e.2).draw (B.threshold i) - (B.A e.1).draw (B.threshold i) : ℤ)
  have h : (fun o => (Grid.sep (B.orientL e o) (B.orientR e o) : ℝ)) =
      (fun o : B.Outcome => (gap o.1 : ℝ)) := by
    funext o
    exact_mod_cast B.sep_draw_eq e he o
  rw [h]
  exact (B.cuts.law.fst (markLaw B.τ B.hτ) (fun i => (gap i : ℝ))).trans
    (GridSite.gap_mean _ _ (B.centered e.1) (B.centered e.2))

def observed {a b : I} (h : Chain I univ B.edges a b)
    (e : I × I) (he : e ∈ B.edges)
    (hL : (B.A e.1).site ≤ 7.50) (hR : -7.50 ≤ (B.A e.2).site) :
    Observed (make inputs) B.law
      (fun o => B.sourceOnly inputs a b o + B.extra inputs o - Grid.delta)
      ((B.A e.2).site - (B.A e.1).site) where
  a := B.orientL e
  b := B.orientR e
  eligible o := ⟨B.orient_left e (k := 150) (by norm_num; linarith only [hL])
    (by norm_num; linarith only [hR]) o, B.orient_right e he o⟩
  crossed := by
    intro o
    have hx := (B.witnesses h inputs o).2.2 e he
    unfold orientL orientR
    split
    · exact Or.inl hx
    · exact Or.inr hx
  near := by
    intro i j
    have hi := B.sep_draw_eq e he i
    have hj := B.sep_draw_eq e he j
    have hh := (B.A e.1).gap_adj (B.A e.2) B.threshold i.1 j.1
    omega
  mean := B.sep_avg e he

theorem inner_window [Grid.Receipts] {a b : I} (h : Chain I univ B.edges a b)
    (e : I × I) (he : e ∈ B.edges)
    (hL : (B.A e.1).site ≤ 4.75) (hR : -4.75 ≤ (B.A e.2).site)
    (budget : B.law.avg (fun o => scaled (B.sourceOnly inputs a b o + B.extra inputs o - Grid.delta))
      ≤ 0.16692231009566) :
    6.341 < (B.A e.2).site - (B.A e.1).site ∧
    6.01 < 0.955 * ((B.A e.2).site - (B.A e.1).site - 3.50/76) := by
  exact exact_graph.inner (B.observed h e he (by linarith) (by linarith))
    (B.orient_left e (k := 95) (by norm_num; linarith only [hL])
      (by norm_num; linarith only [hR])) budget

theorem outer_window [Grid.Receipts] {a b : I} (h : Chain I univ B.edges a b)
    (e : I × I) (he : e ∈ B.edges)
    (hL : (B.A e.1).site ≤ 7.50) (hR : -7.50 ≤ (B.A e.2).site)
    (budget : B.law.avg (fun o => scaled (B.sourceOnly inputs a b o + B.extra inputs o - Grid.delta))
      ≤ 0.16692231009566) :
    6.156 < (B.A e.2).site - (B.A e.1).site ∧
    5.77 < 0.953 * ((B.A e.2).site - (B.A e.1).site - 7.50/76) :=
  exact_graph.outer (B.observed h e he hL hR) budget

end Book
end
end AppendixC.Source

