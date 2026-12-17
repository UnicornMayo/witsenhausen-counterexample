import MContinueRisk

/-! Fixed-receiver accounting for Theorem 5.3. Restrict the state measure
before mapping it through the sender, so overlapping action supports pose
no problem. Endpoints belong to the retained interval. -/
noncomputable section
namespace MainPaper.Continue
open Set MeasureTheory AppendixA AppendixD

def common (a : ℝ) (G : Measure ℝ) (S g : ℝ → ℝ) :=
  a * (∫ x, (S x - x)^2 ∂G) + ∫ s, risk g s ∂G.map S

variable {G : Measure ℝ} {S g : ℝ → ℝ}

theorem common_add (a : ℝ) {G₁ G₂ : Measure ℝ} (hS : Measurable S)
    (hc : Integrable (fun x => (S x - x)^2) G)
    (hr : Integrable (risk g) (G.map S)) (he : G₁ + G₂ = G) :
    common a G S g = common a G₁ S g + common a G₂ S g := by
  subst G
  rw [Measure.map_add _ _ hS] at hr
  unfold common
  rw [Measure.map_add _ _ hS,
    integral_add_measure hc.left_of_add_measure hc.right_of_add_measure,
    integral_add_measure hr.left_of_add_measure hr.right_of_add_measure]
  ring

theorem common_split (a : ℝ) (hS : Measurable S)
    (hc : Integrable (fun x => (S x - x)^2) G) (hj : Overlap.joint (G.map S) id g)
    {I : Set ℝ} (hI : MeasurableSet I) :
    common a G S g = common a (G.restrict I) S g + common a (G.restrict Iᶜ) S g :=
  common_add a hS hc hj.risk_int (Measure.restrict_add_restrict_compl hI)

theorem common_three (a : ℝ) (hS : Measurable S)
    (hc : Integrable (fun x => (S x - x)^2) G) (hj : Overlap.joint (G.map S) id g)
    {I L R : Set ℝ} (hI : MeasurableSet I) (hR : MeasurableSet R)
    (hd : Disjoint L R) (hu : Iᶜ = L ∪ R) :
    common a G S g = common a (G.restrict I) S g + common a (G.restrict L) S g +
      common a (G.restrict R) S g := by
  have he : G.restrict L + G.restrict R = G.restrict Iᶜ := by
    rw [hu, Measure.restrict_union hd hR]
  have hr : Integrable (risk g) (G.map S) := hj.risk_int
  rw [common_split a hS hc hj hI, add_assoc,
    common_add a hS (hc.mono_measure Measure.restrict_le_self)
      (hr.mono_measure (Measure.map_mono Measure.restrict_le_self hS)) he]

theorem common_Iic (a : ℝ) (hS : Measurable S)
    (hc : Integrable (fun x => (S x - x)^2) G) (hj : Overlap.joint (G.map S) id g)
    (q : ℝ) : common a G S g =
      common a (G.restrict (Iic q)) S g + common a (G.restrict (Ioi q)) S g := by
  rw [common_split a hS hc hj (measurableSet_Iic (a := q)), compl_Iic]

theorem common_Icc (a : ℝ) (hS : Measurable S)
    (hc : Integrable (fun x => (S x - x)^2) G) (hj : Overlap.joint (G.map S) id g)
    {p q : ℝ} (hpq : p ≤ q) : common a G S g =
      common a (G.restrict (Icc p q)) S g + common a (G.restrict (Iio p)) S g +
        common a (G.restrict (Ioi q)) S g := by
  refine common_three a hS hc hj measurableSet_Icc measurableSet_Ioi ?_ ?_
  · exact Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hpq) (lt_trans hy hx)
  ext x
  simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]

#print axioms common_add
#print axioms common_split
#print axioms common_three
#print axioms common_Iic
#print axioms common_Icc
end MainPaper.Continue
