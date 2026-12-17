import CInterpolation
import MProjectionMain

/-! Derive the signed price comparison from the actual estimator.
All densities l are in observation coordinates. -/
noncomputable section
namespace GridTransfer
open MeasureTheory AppendixC.Source MainPaper.Budget Real Finset
set_option maxHeartbeats 1500000

def targets {I : Type} (z : I → ℝ) (i : I) (_ : ℝ) := z i

section
variable {I : Type} [Fintype I] {l : I → ℝ → ℝ}

theorem constant_data (z : I → ℝ) (hp : ∀ i y, 0 ≤ l i y) (hi : ∀ i, Integrable (l i)) :
    Data l (targets z) := by
  refine ⟨hp,hi,fun i => ?_⟩
  have ht : Integrable (total l) := integrable_finsetSum univ fun i _ => hi i
  have hn (y) : 0 ≤ total l y := sum_nonneg fun i _ => hp i y
  unfold targets
  rw [memLp_two_iff_integrable_sq measurable_const.aestronglyMeasurable]
  exact (weighted_int ht hn _).mpr (ht.mul_const (z i^2))

theorem estimator_mem {z : I → ℝ} (d : Data l (targets z)) {g : ℝ → ℝ} (hg : Measurable g)
    (he : ∀ i, Integrable (err l (targets z) i g)) : MemLp g 2 (ν l) := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  apply (weighted_int d.total_int d.total_pos _).mpr
  have hi (i : I) : Integrable (fun y => l i y * (g y)^2) := by
    apply (((he i).add ((d.int i).mul_const (z i^2))).const_mul 2).mono_nonneg
    · exact ((d.int i).aestronglyMeasurable.mul (hg.pow_const 2).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun _ => mul_nonneg (d.pos _ _) (sq_nonneg _)
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [Pi.add_apply,err,targets]
    linarith only [mul_nonneg (d.pos i y) (sq_nonneg (g y-2*z i))]
  simp only [total,sum_mul]
  exact integrable_finsetSum univ fun i _ => hi i
end

variable {Ω : Type*} [Fintype Ω] {η ν₀ a : ℝ} {n : ℕ}
variable {B : Book Ω (Fin (n+1)) (Fin n) η ν₀} (P : Path B a)
def mid (i : Fin n) := (P.z i.castSucc+P.z i.succ)/2

structure Matched (l : Fin (n+1) → ℝ → ℝ) : Prop where
  ordered : StrictMono P.z
  first : ∀ i, B.start i = i.castSucc
  second : ∀ i, B.stop i = i.succ
  positive : ∀ i y, 0 < l i y
  integrable : ∀ i, Integrable (l i)
  weights : ∀ i, 0 ≤ B.w i
  left : ∀ i y, (B.edge i).left.θ y (B.edge i).d =
    log ((B.edge i).d^2 * l i.castSucc (mid P i + y))
  right : ∀ i y, (B.edge i).right.θ y (B.edge i).d =
    log ((B.edge i).d^2 * l i.succ (mid P i + y))

variable {P} {l : Fin (n+1) → ℝ → ℝ}

theorem Matched.binary (m : Matched P l) (i : Fin n) :
    (B.edge i).value = Binary.harmonic (duo l i.castSucc i.succ)
      (duo (targets P.z) i.castSucc i.succ) (B.w i.castSucc) (B.w i.succ) := by
  have hh : (B.edge i).d = P.z i.succ - P.z i.castSucc := by
    rw [P.spacing, m.first, m.second]
  have hd : 0 < (B.edge i).d := hh.trans_gt (sub_pos.mpr (m.ordered Fin.castSucc_lt_succ))
  have hw : B.law.avg (B.edge i).left.w = B.w i.castSucc := by
    rw [(B.edge i).hleft,m.first]
    rfl
  have hv : B.law.avg (B.edge i).right.w = B.w i.succ := by
    rw [(B.edge i).hright,m.second]
    rfl
  unfold Edge.value Binary.harmonic
  conv_rhs => rw [← integral_add_left_eq_self _ (mid P i)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only [full,Kernel.original,duo,targets]
  unfold Book.law at hw hv
  rw [hw,hv,m.left,m.right,midpoint _ _ _ _ _ hd (m.positive _ _) (m.positive _ _),hh]
  unfold Tilt.harmonic
  ring

theorem Matched.exact_nonpos (m : Matched P l) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : ∀ i, Integrable (err l (targets P.z) i g))
    (hb : ∀ i, risk l (targets P.z) i g ≤ B.xi i) : B.exactCost ≤ 0 := by
  have d := constant_data P.z (fun i y => (m.positive i y).le) m.integrable
  have ho : Monotone (targets P.z) := fun _ _ hij _ => m.ordered.monotone hij
  have hh := adjacent_projections d ho (estimator_mem d hg hi) m.weights
  unfold Book.exactCost
  simp_rw [m.binary]
  exact sub_nonpos.mpr (hh.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (m.weights i)))

variable {N : Type*} [Fintype N]

/-- The physical list needs no assumed integral comparison. A candidate
in the simplified rule below H suffices at each state. -/
theorem grid_transfer_estimator (m : Matched P l) {g H : ℝ → ℝ} (hg : Measurable g)
    (hi : ∀ i, Integrable (err l (targets P.z) i g))
    (hb : ∀ i, risk l (targets P.z) i g ≤ B.xi i)
    (G : Measure ℝ) [IsFiniteMeasure G] (hG : G.real Set.univ ≤ 1)
    {h q : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (hν : 0 ≤ ν₀) (hq : 0 ≤ q)
    (nodes mass : N → ℝ) (hat : N → ℝ → ℝ)
    (f : Ω × (Fin (n+1) → Bool) → N → ℝ)
    (hH : Integrable H G) (hhat : ∀ i, Integrable (hat i) G)
    (hmass : ∀ i, 0 ≤ mass i ∧ mass i ≤ ∫ x, hat i x ∂G)
    (hfloor : ∀ u i, -q ≤ f u i)
    (hn : ∀ u i, P.Tests u (nodes i) (f u i) (Incident (P.Z u.1) (nodes i)))
    (hx : ∀ᵐ x ∂G, P.Active x (H x) ∧ Nonempty (P.Mesh nodes x h (fun i => hat i x))) :
    B.law.avg (adjusted B a h q mass f) ≤ ∫ x, H x ∂G :=
  grid_transfer P G hG ha hη hν hq nodes mass hat f H H hH hhat hmass hfloor hn hx
    (add_le_of_nonpos_right (m.exact_nonpos hg hi hb))
end GridTransfer
