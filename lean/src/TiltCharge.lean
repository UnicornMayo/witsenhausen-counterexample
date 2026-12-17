import TiltEdge

/-!
# Integer vertex charges

The maximum over incident knots in Grid.charge includes the actual neighbor
used by a mark draw. Labels must be consecutive within their own type, or equal.
-/
namespace AppendixC.Source
open Finset Grid
noncomputable section

def neighbors (a b : Mark) : Prop :=
  (a.val < 25 ↔ b.val < 25) ∧ a.val ≤ b.val+1 ∧ b.val ≤ a.val+1

theorem neighbors.symm {a b : Mark} (h : neighbors a b) : neighbors b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

def covUnits (t : Rows) (i n m : ℕ) : ℕ :=
  (weight t i m - weight t i n).natAbs * (mark m - mark n).natAbs * 2500000

def incident (t : Rows) (i n : ℕ) : ℕ :=
  max (if n == 0 || n == 25 then 0 else covUnits t i n (n-1))
    (if n == 24 || n == 37 then 0 else covUnits t i n (n+1))

theorem incident_bound (t : Rows) (i : ℕ) {a b : Mark} (h : neighbors a b) :
    covUnits t i a.val b.val ≤ incident t i a.val := by
  unfold incident
  unfold neighbors at h
  rcases (show b.val = a.val ∨ b.val = a.val-1 ∧ 0 < a.val ∨ b.val = a.val+1 by omega) with hh|hh|hh
  · simp [hh, covUnits]
  · refine le_max_of_le_left ?_
    simp only [hh.1, Bool.or_eq_true, beq_iff_eq]
    split <;> omega
  · refine le_max_of_le_right ?_
    simp only [hh, Bool.or_eq_true, beq_iff_eq]
    split <;> omega

def errMark (a : Mark) := (mark a.val : ℝ)/200

def feeWeight (t : Rows) (i : ℕ) (a : Mark) := (weight t i a.val : ℝ) / Grid.scale

def feePenalty (t : Rows) (i : ℕ) (a : Mark) := (incident t i a.val : ℝ) / (S:ℝ)^2

theorem charge_formula (t : Rows) (i : ℕ) (a : Mark) :
    (charge t i a.val : ℝ) / (S:ℝ)^2 =
      feeWeight t i a * errMark a + feePenalty t i a := by
  change ((weight t i a.val * mark a.val * 10000000 + (incident t i a.val : ℤ) : ℤ) : ℝ)
    / (S:ℝ)^2 = _
  unfold feeWeight errMark feePenalty
  norm_num [Grid.scale, S]
  ring

theorem penalty_bound (t : Rows) (i : ℕ) {a b : Mark} (h : neighbors a b) :
    |feeWeight t i b - feeWeight t i a| * |errMark b - errMark a| / 4 ≤
      feePenalty t i a := by
  have hh : (covUnits t i a.val b.val : ℝ) ≤ incident t i a.val := by
    exact_mod_cast incident_bound t i h
  unfold feeWeight errMark feePenalty
  rw [← sub_div, ← sub_div, abs_div, abs_div]
  norm_num [Grid.scale, S, covUnits, Nat.cast_natAbs, Int.cast_abs] at hh ⊢
  linarith only [hh]

def knotPair (u : Bool → Mark) := neighbors (u false) (u true)

theorem penalty_pair (t : Rows) (i : ℕ) {u : Bool → Mark} (hu : knotPair u) (b : Bool) :
    |feeWeight t i (u true) - feeWeight t i (u false)| *
      |errMark (u true) - errMark (u false)| / 4 ≤ feePenalty t i (u b) := by
  cases b
  · exact penalty_bound t i hu
  · rw [abs_sub_comm (feeWeight _ _ _), abs_sub_comm (errMark _)]
    exact penalty_bound t i (neighbors.symm hu)

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- Independent interpolation at one site, allowing arbitrary location law
and all other marks to be drawn at the same time. -/
theorem charge_transfer (A : GridSite) (t : Rows) (p : Law Ω)
    {z : Ω → ℝ} (hz : ∀ i, 0 ≤ z i) {τ : I → ℝ} (hτ : ∀ j, 0 ≤ τ j ∧ τ j ≤ 1)
    (j : I) {u : Bool → Mark} (hu : knotPair u) :
    A.expected t p (markLaw τ hτ) z (fun b => u (b j)) *
        ((1-τ j)*errMark (u false) + τ j*errMark (u true)) ≤
      (p.pair (markLaw τ hτ)).avg (fun a =>
        (charge t (A.v (u (a.2 j)) (z a.1) (hz a.1)).1.val (u (a.2 j)).val : ℝ)/(S:ℝ)^2) := by
  let loc (i : Ω) := (A.draw (z i) + 480).toNat
  have hw (i : Ω) (b : Bool) : feeWeight t (loc i) (u b) =
      (col t (u b).val (A.draw (z i)).natAbs : ℝ) / Grid.scale := by
    have hh : center (loc i) = A.draw (z i) := A.v_center (u b) (z i) (hz i)
    unfold feeWeight weight
    rw [hh]
    rfl
  have h := mark_deduction p hτ j
    (fun i b => feeWeight t (loc i) (u b))
    (fun i b => feePenalty t (loc i) (u b))
    (fun b => errMark (u b)) (fun i b => penalty_pair t (loc i) hu b)
  simp only [charge_formula]
  simp only [hw] at h
  unfold GridSite.expected GridSite.lookup
  change _ ≤ (p.pair (markLaw τ hτ)).avg (fun a =>
    feeWeight t (loc a.1) (u (a.2 j)) * errMark (u (a.2 j)) + feePenalty t (loc a.1) (u (a.2 j)))
  simp only [hw]
  exact h

variable {E : Type*}

omit [DecidableEq I] in
theorem Law.signed_ledger (p : Law Ω) (edges : Finset E)
    (pos : E → Ω → ℤ) (neg : I → Ω → ℤ) (U : E → ℝ) (V : I → ℝ)
    (hpos : ∀ e ∈ edges, p.avg (fun o => (pos e o : ℝ) / (S:ℝ)^2) ≤ U e)
    (hneg : ∀ i, V i ≤ p.avg (fun o => (neg i o : ℝ) / (S:ℝ)^2)) :
    p.avg (fun o => (((∑ e ∈ edges, pos e o) - ∑ i, neg i o : ℤ) : ℝ) / (S:ℝ)^2) ≤
      (∑ e ∈ edges, U e) - ∑ i, V i := by
  have h1 := sum_le_sum hpos
  have h2 := sum_le_sum (s := univ) (fun i _ => hneg i)
  apply le_trans _ (sub_le_sub h1 h2)
  simp only [Law.avg, Int.cast_sub, Int.cast_sum, sub_div, sum_div, mul_sub,
    sum_sub_distrib, mul_sum]
  rw [sum_comm (s := univ) (t := edges)]
  exact le_of_eq (congrArg ((∑ e ∈ edges, ∑ o : Ω, p.w o * ((pos e o : ℝ)/(S:ℝ)^2)) - ·) sum_comm)

/-- A finite list may use any indexing. Each ordered edge is charged once.
The allowed graph condition depends only on type and separation. -/
structure Book (I : Type*) [Fintype I] where
  A : I → GridSite
  u : I → Bool → Mark
  τ : I → ℝ
  hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1
  knots : ∀ i, knotPair (u i)
  types : ∀ i b, decide ((u i b).val < 25) = (A i).mask
  edges : Finset (I × I)
  sep : ∀ e ∈ edges, 3.60 < (A e.2).site - (A e.1).site
  sepA : ∀ e ∈ edges, (A e.1).mask = true ∨ (A e.2).mask = true →
    4.20 < (A e.2).site - (A e.1).site

namespace Book
variable (B : Book I)

def cuts : Cuts :=
  allCuts (fun i => (B.A i).a) (fun i => ⟨(B.A i).lo, (B.A i).hi.le⟩)

abbrev Location := {z // z ∈ B.cuts.nodes}
abbrev Outcome := B.Location × (I → Bool)

def threshold (o : B.Location) : ℝ := o.val

omit [DecidableEq I] in
theorem nonneg (o : B.Location) : 0 ≤ B.threshold o := B.cuts.lo _ o.property

omit [DecidableEq I] in
theorem centered (i : I) : (B.A i).centered B.cuts.law B.threshold := by
  apply B.cuts.cdf
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem (fun j => (B.A j).a) (mem_univ i)))

def labels (i : I) (m : I → Bool) := B.u i (m i)

def law := B.cuts.law.pair (markLaw B.τ B.hτ)

def vertex (o : B.Outcome) (i : I) :=
  (B.A i).v (B.labels i o.2) (B.threshold o.1) (B.nonneg o.1)

omit [DecidableEq I] in
theorem allowed (o : B.Outcome) (e : I × I) (he : e ∈ B.edges) :
    ok (B.vertex o e.1) (mirror (B.vertex o e.2)) :=
  GridSite.allowed _ _ (B.centered e.1) (B.centered e.2) B.nonneg _ _
    (B.types _ _) (B.types _ _) (B.sep _ he) (B.sepA _ he) o.1

variable (t : Rows)

def trueW (i : I) :=
  (B.A i).expected t B.cuts.law (markLaw B.τ B.hτ) B.threshold (B.labels i)

def trueMark (i : I) :=
  (1-B.τ i)*errMark (B.u i false) + B.τ i*errMark (B.u i true)

def term (e : I × I) :=
  Tilt.credit (B.A e.1).mask (B.A e.2).mask ((B.A e.2).site - (B.A e.1).site)
    (B.trueW t e.1) (B.trueW t e.2) (fun _ => 0) / Real.sqrt (2*Real.pi)

def trueCredit := (∑ e ∈ B.edges, B.term t e) - ∑ i, B.trueW t i * B.trueMark i

def edge (e : I × I) (o : B.Outcome) :=
  gapBinary (make t) (B.vertex o e.1) (mirror (B.vertex o e.2))

def bill (i : I) (o : B.Outcome) :=
  charge t (B.vertex o i).1.val (B.vertex o i).2.val

def extra (o : B.Outcome) := (∑ e ∈ B.edges, B.edge t e o) - ∑ i, B.bill t i o

/-- The `hcharge` input to Source.expected_net for all graph vertices and
all listed directed edges. The same joint draw applies to all terms. -/
theorem ledger (ht : ValidSamples t) (hw : adjacentCheck t = true) :
    B.law.avg (fun o => (B.extra t o : ℝ)/(S:ℝ)^2) ≤ B.trueCredit t := by
  apply B.law.signed_ledger B.edges (B.edge t) (B.bill t) (B.term t) (fun i => B.trueW t i * B.trueMark i)
  · intro e he
    exact GridSite.mesh_transfer _ _ (markLaw B.τ B.hτ)
      (B.centered e.1) (B.centered e.2) B.nonneg ht hw (B.labels e.1) (B.labels e.2)
      (fun _ => B.types _ _) (fun _ => B.types _ _) (B.sep e he)
  · intro i
    exact charge_transfer _ t B.cuts.law B.nonneg B.hτ i (B.knots i)

end Book

end
end AppendixC.Source

