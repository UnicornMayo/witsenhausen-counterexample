import MResponseIntegral
import MStrictResult

/-! The rank reassignment of Corollary 3.4 as a sender policy. Endpoints
of the open switch windows retain the original action, including the
original value at each switch. -/
noncomputable section
namespace MainPaper.Response
open MeasureTheory Set Function Filter Topology MainPaper.Strict MainPaper.Carry
open MainPaper.Scalar (rank)

variable {G : Measure ℝ} {Q T S : ℝ → ℝ} {a : ℝ} {ι : Type} [Fintype ι]

def assignment (_q : Quantile G) (T : ℝ → ℝ) (u z : ι → ℝ) (ε : ℝ) : ℝ → ℝ :=
  moved T u z ε ∘ rank G

theorem rank_push (q : Quantile G) : G.map (rank G) = R := by
  calc
    _ = R.map (rank G ∘ q.Q) := (q.rank_law q.rank_cont.measurable).symm
    _ = R.map id := Measure.map_congr (ranks_ae.mono fun x hx => q.right x hx)
    _ = R := Measure.map_id

theorem assignment_meas (q : Quantile G) (b : Regular q.Q T a)
    (u z : ι → ℝ) (ε : ℝ) : Measurable (assignment q T u z ε) :=
  (moved_meas b.signal u z ε).comp q.rank_cont.measurable

theorem assignment_law (q : Quantile G) (b : Regular q.Q T a)
    (u z : ι → ℝ) (ε : ℝ) :
    G.map (assignment q T u z ε) = law T u z ε := by
  rw [assignment, ← Measure.map_map (moved_meas b.signal u z ε) q.rank_cont.measurable,
    rank_push q, law]

theorem assignment_mem (q : Quantile G) (b : Regular q.Q T a)
    (u z : ι → ℝ) (ε : ℝ) : MemLp (assignment q T u z ε) 2 G :=
  (moved_mem b.second u z ε).comp_measurePreserving
    (show MeasurePreserving (rank G) G R from ⟨q.rank_cont.measurable, rank_push q⟩)

theorem assignment_exact (q : Quantile G) (P : Policy G a S) {u : ι → ℝ}
    (hi : Injective u) (hu : ∀ i, u i ∈ U) (z : ι → ℝ) :
    ∀ᶠ ε in 𝓝 0, ∀ x,
      (∀ i, rank G x ∈ window (u i) (z i) ε →
        assignment q (S ∘ q.Q) u z ε x =
          if 0 < ε * z i then leftLim S (q.Q (u i)) else rightLim S (q.Q (u i))) ∧
      ((∀ i, rank G x ∉ window (u i) (z i) ε) → assignment q (S ∘ q.Q) u z ε x = S x) := by
  have hr (x : ℝ) : rightLim S x = S x :=
    rightLim_eq_of_tendsto ((P.right x).mono Ioi_subset_Ici_self)
  filter_upwards [apart_small u z] with ε he x
  constructor
  · intro i hx
    rw [assignment, comp_apply, moved_inside _ hi he hx, side, q.left_lim P.mono (hu i), hr]
    rfl
  intro hx
  rw [assignment, comp_apply, moved_off _ hx, comp_apply, q.left x]

#print axioms rank_push
#print axioms assignment_meas
#print axioms assignment_law
#print axioms assignment_mem
#print axioms assignment_exact
end MainPaper.Response
