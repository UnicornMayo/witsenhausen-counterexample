import MCarryPolicy
import MCarryLimits
import MCarryCovariance

noncomputable section
namespace MainPaper.Carry
open MeasureTheory AppendixA AppendixF MainPaper.Scalar Set
set_option maxHeartbeats 1800000

variable {G : Measure ℝ} {a : ℝ} {S : ℝ → ℝ}

theorem Policy.ranked (b : Policy G a S) (q : Quantile G) :
    RankPolicy q.Q (S ∘ q.Q) a := by
  have hm := b.mono.measurable
  refine ⟨⟨b.pos,q.cont,q.meas,q.strict.monotoneOn,
    fun _ hu _ hv huv => b.mono (q.strict.monotoneOn hu hv huv),
    q.right_cont b.right,?_⟩,q.mem_sq b.state,hm.comp q.meas,q.mem_sq b.signal⟩
  intro u _ t
  rw [q.rank_law hm]
  simp only [profile,Function.comp_apply]
  linarith only [b.best (q.Q u) t]

theorem carry (b : Policy G a S) (q : Quantile G) (D : Shift) :
    fittedCost a G (q.move D S) - fittedCost a G S =
      increase q.Q (S ∘ q.Q) a D - saving (S ∘ q.Q) D := by
  rw [q.state_cost a (q.move_meas D b.mono.measurable) (q.move_ae D S),
    q.state_cost a b.mono.measurable (Filter.EventuallyEq.refl (ae R) (S ∘ q.Q))]
  exact (b.ranked q).carry D

theorem jump_contribution (b : Policy G a S) (q : Quantile G) (D : Shift)
    {u : ℝ} (hu : u ∈ U) :
    2*a * (∫ t in ({u} : Set ℝ), area q.Q (D.v t) t ∂dT (S ∘ q.Q)) =
      2*a * (S (q.Q u) - Function.leftLim S (q.Q u)) * area q.Q (D.v u) u := by
  rw [(b.ranked q).jump D hu,q.left_lim b.mono hu]
  rfl

def change (T f : ℝ → ℝ) (y : ℝ) :=
  ∫ u in U, deriv f u * ((T u - Mix.g (R.map T) y) * phi (y - T u))

theorem deriv_pos {f : ℝ → ℝ} (hc : tsupport f ⊆ U)
    (hp : ∀ u ∈ U, 0 < 1 + deriv f u) (u : ℝ) : 0 < 1 + deriv f u := by
  by_cases h : u ∈ U
  · exact hp u h
  rw [deriv_of_notMem_tsupport (fun hu => h (hc hu)),add_zero]
  exact zero_lt_one

theorem change_eq (T : ℝ → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : tsupport f ⊆ U)
    (hp : ∀ u, 0 < 1 + deriv f u) :
    Uchange (Shift.smooth hf hc hp) T = change T f := by
  funext y
  simp only [Uchange,Shift.smooth_w,add_sub_cancel_left,change,R]

/-- The smooth form of Theorem 3.2. The displacement is extended by zero
off the open interval of ranks. -/
theorem smooth_carry (b : Policy G a S) (q : Quantile G)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : tsupport f ⊆ U)
    (hp : ∀ u ∈ U, 0 < 1 + deriv f u) :
    let D := Shift.smooth hf hc (deriv_pos hc hp)
    let S' := q.move D S
    let T := S ∘ q.Q
    fittedCost a G S' - fittedCost a G S =
      2*a * (∫ u in U, area q.Q (u+f u) u ∂dT T) -
        ∫ y, (change T f y)^2 / Mix.p (G.map S') y := by
  intro D S' T
  unfold S' T
  rw [carry b q D, saving,increase,q.move_law D b.mono.measurable]
  unfold D
  rw [change_eq]
  simp only [Shift.smooth_v]

#print axioms Policy.ranked
#print axioms carry
#print axioms jump_contribution
#print axioms smooth_carry
end MainPaper.Carry
