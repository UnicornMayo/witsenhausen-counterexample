import SitePath

/-! A.1, B and C.1 together. The local bound is derived from a
displacement test only when the value is below the cap. -/
noncomputable section
namespace GridTransfer.SiteLink
open WitsExt MeasureTheory
open AppendixA (risk Estimator)
set_option maxHeartbeats 1800000

variable {Ω N : Type*} [Fintype Ω] [Fintype N] {η ν a : ℝ} {n : ℕ}
variable {B : Book Ω (Fin (n+1)) (Fin n) η ν}
variable {A : Layout B} {d : ℝ → Site.Data} {g : ℝ → ℝ} {I : Set ℝ}

structure Conditions (p : Prices A d a) (g : ℝ → ℝ) (I : Set ℝ) where
  all : Set ℝ
  ξ : ℝ → ℝ
  ι : ℝ → Type*
  family : ∀ z, Gap.Family (ι z)
  R : ℝ → ℝ
  d₀ : ℝ
  L : ℝ
  hd : 0 < d₀
  large : A.cap-A.c ≤ a*d₀^2
  slope : 4*a*(A.cap-A.c) ≤ L^2
  gap : A.gap = (2*A.c-A.cap)/L
  levels : ∀ i, ξ (A.z i) = B.xi i
  radii : ∀ i, A.R i = R (A.z i)
  geometry : Gap.Sites (risk g) a A.c A.cap d₀ all p.path.positions
  price : Gap.Radius family g p.path.positions R A.c A.cap d₀ L
  coeff : ∀ z ∈ all, (d z).a = a
  finite : ∀ z ∈ all, (d z).FiniteAt (ξ z)
  test : ∀ x ∈ I, ∀ s, Gap.Minimizes a (risk g) x s → Gap.H a (risk g) x < A.cap →
    ∀ z ∈ all, |s-z| ≤ d₀ → |s-z| ≤ (d z).T ∧
      (d z).W |s-z| (ξ z) ≤ risk g s - (s-z)*(-2*a*(d z).τ z) + a*(s-z)^2
  omission : ∀ z ∈ all, z ∉ p.path.positions → ∀ v ∈ I, A.cap ≤ (d z).price z (ξ z) v

variable {p : Prices A d a} {l : Fin (n+1) → ℝ → ℝ}

def Conditions.model (u : Conditions p g I) : LocalModel p.path g I where
  all := u.all
  localCost z := (d z).price z (u.ξ z)
  ι := u.ι
  family := u.family
  R := u.R
  d₀ := u.d₀
  L := u.L
  hd := u.hd
  large := u.large
  slope := u.slope
  gap := u.gap
  site i x := by
    change (d (A.z i)).price (A.z i) (u.ξ (A.z i)) x = p.path.site i (A.z i) (B.xi i) x
    rw [u.levels,p.original]
  radii := u.radii
  geometry := u.geometry
  price := u.price
  bound x hx s hs z hz hd := by
    refine Site.Data.local_cost (e:=risk g) (u.finite z hz) (slope := -2*a*(d z).τ z)
      ?_ ?_ hd ?_
    · rw [u.coeff z hz]
    · rw [u.coeff z hz,sub_sq_comm x s,hs.value]
    · intro hC h
      rw [add_sub_cancel,u.coeff z hz]
      exact u.test x hx s hs hC z hz h
  omission := u.omission

theorem site_error_int (m : Matched p.path l) (hg : Estimator g)
    (hle : ∀ i y, l i y ≤ AppendixA.phi (y-A.z i)) (i : Fin (n+1)) :
    Integrable (MainPaper.Budget.err l (targets A.z) i g) := by
  apply (Gap.loss_int Gap.one hg (A.z i)).mono_nonneg
  · exact (m.integrable i).aestronglyMeasurable.mul
      ((hg.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => mul_nonneg (m.positive i y).le (sq_nonneg _)
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [MainPaper.Budget.err,targets,Gap.loss,Gap.density,Gap.one,one_mul]
  exact mul_le_mul_of_nonneg_right (hle i y) (sq_nonneg _)

/-- C.1 for a nonempty path with the general A.1 site formula and B radii.
At mesh nodes that coincide with sites only the site's own price is needed. -/
theorem transfer (u : Conditions p g I) (m : Matched p.path l) (hg : Estimator g)
    (hle : ∀ i y, l i y ≤ AppendixA.phi (y-A.z i))
    (hb : ∀ i, MainPaper.Budget.risk l (targets A.z) i g ≤ B.xi i)
    (G : Measure ℝ) [IsFiniteMeasure G] (hG : G.real Set.univ ≤ 1)
    {h q : ℝ} (ha : 0 < a) (hη : 0 < η) (hν : 0 ≤ ν) (hq : 0 ≤ q)
    (nodes mass : N → ℝ) (hat : N → ℝ → ℝ)
    (f : Ω × (Fin (n+1) → Bool) → N → ℝ)
    (hhat : ∀ i, Integrable (hat i) G)
    (hmass : ∀ i, 0 ≤ mass i ∧ mass i ≤ ∫ x, hat i x ∂G)
    (hfloor : ∀ o i, -q ≤ f o i)
    (hn : ∀ o i, p.path.Node o (nodes i) (f o i))
    (hx : ∀ᵐ x ∂G, x ∈ I ∧ Nonempty (p.path.Mesh nodes x h (fun i => hat i x))) :
    B.law.avg (adjusted B a h q mass f) ≤ ∫ x, Gap.H a (risk g) x ∂G :=
  physical_grid_transfer u.model m hg (site_error_int m hg hle) hb G hG ha hη hν hq
    nodes mass hat f hhat hmass hfloor (fun o i => p.mesh.closed_tests ha.le hη (hn o i)) hx

end GridTransfer.SiteLink
