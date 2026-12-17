import MCarryRank
import MCarryQuantile
import MScalarRestrict

noncomputable section
namespace MainPaper.Carry
open MeasureTheory Set AppendixA AppendixF MainPaper.Scalar
set_option maxHeartbeats 1800000

/-- Right-continuous best response to the receiver fitted to this sender. -/
structure Policy (G : Measure ℝ) (a : ℝ) (S : ℝ → ℝ) : Prop where
  pos : 0 < a
  state : MemLp id 2 G
  signal : MemLp S 2 G
  right : ∀ x, ContinuousWithinAt S (Ici x) x
  best : ∀ x t, a*(S x-x)^2 + risk (Mix.g (G.map S)) (S x) ≤
    a*(t-x)^2 + risk (Mix.g (G.map S)) t

variable {G : Measure ℝ} {a : ℝ} {S : ℝ → ℝ}
theorem Policy.mono (b : Policy G a S) : Monotone S := by
  intro x y h
  rcases h.eq_or_lt with he|hlt
  · rw [he]
  by_contra! hs
  have hd := mul_pos b.pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hs))
  linarith only [b.best x (S y),b.best y (S x),hd]

namespace Quantile
variable (q : Quantile G)

def move (D : Shift) (S : ℝ → ℝ) := ((S ∘ q.Q) ∘ D.v.symm) ∘ rank G

theorem move_meas (D : Shift) (hS : Measurable S) :
    Measurable (q.move D S) :=
  (((hS.comp q.meas).comp D.v.symm.continuous.measurable).comp q.rank_cont.measurable)

theorem rank_law (hS : Measurable S) : R.map (S ∘ q.Q) = G.map S := by
  rw [← Measure.map_map hS q.meas,q.map]

theorem move_ae (D : Shift) (S : ℝ → ℝ) :
    q.move D S ∘ q.Q =ᵐ[R] (S ∘ q.Q) ∘ D.v.symm := by
  filter_upwards [ranks_ae] with x hx
  simp only [move,Function.comp_apply,q.right x hx]

theorem move_at (D : Shift) (S : ℝ → ℝ) {u : ℝ} (hu : u ∈ U) :
    q.move D S (q.Q (D.v u)) = S (q.Q u) := by
  simp only [move,Function.comp_apply,q.right _ ((D.mem_iff u).mpr hu),OrderIso.symm_apply_apply]

theorem move_law (D : Shift) (hS : Measurable S) :
    G.map (q.move D S) = R.map ((S ∘ q.Q) ∘ D.v.symm) := by
  rw [← q.rank_law (q.move_meas D hS)]
  exact Measure.map_congr (q.move_ae D S)

theorem state_cost (a : ℝ) {V : ℝ → ℝ} (hS : Measurable S) (he : S ∘ q.Q =ᵐ[R] V) :
    fittedCost a G S = J a q.Q V := by
  unfold fittedCost J
  rw [←q.rank_law hS, Measure.map_congr he]
  congr 2
  have h : Measurable (fun x => (S x - x)^2) := (hS.sub measurable_id).pow_const 2
  conv_lhs => rw [←q.map,integral_map q.meas.aemeasurable h.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [he] with u hu
  rw [←hu,Function.comp_apply]

theorem mem_sq (q : Quantile G) {S : ℝ → ℝ} (h : MemLp S 2 G) : MemLp (S ∘ q.Q) 2 R :=
  h.comp_measurePreserving ⟨q.meas,q.map⟩

theorem move_sq (D : Shift) (hS : Measurable S) (h₂ : MemLp S 2 G) :
    MemLp (q.move D S) 2 G := by
  have h' := moved_sq D (hS.comp q.meas) (q.mem_sq h₂)
  rw [memLp_two_iff_integrable_sq (q.move_meas D hS).aestronglyMeasurable]
  conv_rhs => rw [← q.map]
  apply (integrable_map_measure ((q.move_meas D hS).pow_const 2).aestronglyMeasurable
    q.meas.aemeasurable).mpr
  apply h'.integrable_sq.congr
  filter_upwards [q.move_ae D S] with x hx
  exact congrArg (fun y => y^2) hx.symm
end Quantile
end MainPaper.Carry
