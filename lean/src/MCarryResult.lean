import MCarryMain

noncomputable section
namespace MainPaper.Carry
open MeasureTheory MainPaper.Scalar AppendixF Set
set_option maxHeartbeats 1500000

/-- Relative rank and mass ratio on a linear piece, regardless of the other pieces. -/
theorem linear_piece {l r b c x y : ℝ} (hl : l < r) (hb : b < c)
    (hy : y = x + ((b-l) + ((c-r)-(b-l))/(r-l)*(x-l))) :
    1 + ((c-r)-(b-l))/(r-l) = (c-b)/(r-l) ∧ (y-b)/(c-b) = (x-l)/(r-l) := by
  have h₁ := (sub_pos.mpr hl).ne'
  have h₂ := (sub_pos.mpr hb).ne'
  subst y
  constructor <;> field_simp <;> ring

/-- Theorem 3.2 under the density hypotheses in the paper. -/
theorem density_carry {G : Measure ℝ} [IsProbabilityMeasure G] {γ : ℝ → ℝ}
    (hγ : Continuous γ) (hpos : ∀ x, 0 < γ x)
    (hG : G = volume.withDensity (fun x => ENNReal.ofReal (γ x)))
    {a : ℝ} {S : ℝ → ℝ} (b : Policy G a S)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : tsupport f ⊆ U)
    (hp : ∀ u ∈ U, 0 < 1 + deriv f u) :
    let q := quantile_density G hγ hpos hG
    let D := Shift.smooth hf hc (deriv_pos hc hp)
    let S' := q.move D S
    let T := S ∘ q.Q
    (∀ u ∈ U, S' (q.Q (u+f u)) = T u) ∧ MemLp S' 2 G ∧
    fittedCost a G S' - fittedCost a G S =
      2*a * (∫ u in U, area q.Q (u+f u) u ∂dT T) -
        (∫ y, (change T f y)^2 / Mix.p (G.map S') y) ∧
    ∀ u ∈ U, (dT T).real {u} = T u - Function.leftLim T u ∧
      2*a * (∫ t in ({u} : Set ℝ), area q.Q (t+f t) t ∂dT T) =
        2*a * (T u - Function.leftLim T u) * area q.Q (u+f u) u := by
  intro q D S' T
  have hb := b.ranked q
  refine ⟨fun u hu => q.move_at D S hu, q.move_sq D b.mono.measurable b.signal,
    smooth_carry b q hf hc hp,fun u hu => ⟨atom hb.ordered hb.right hu, hb.jump D hu⟩⟩

#print axioms density_carry
end MainPaper.Carry
