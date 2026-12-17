import ESeriesHeatResidue
import ESeriesHeatFlank

/-! The finite center enclosure, with the exact sign and normalization
of each term in heat_center. -/
noncomputable section
namespace AppendixE.Series.Thermal
open Real MeasureTheory Set Filter Topology AppendixA
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

def twoSided (D L : ℝ) (n : ℕ) (t : ℝ) :=
  lap (1/2) t * ψ n ((t+L)/D)

theorem split (D L : ℝ) (n : ℕ) :
    center D L n = remainder D (L/D) n + V D L (-1) n + V D L 1 n := by
  have hi := center_int D L n
  have hf (t : ℝ) : residual t*ψ n (L/D+t/D) =
      Space.K t*ψ n ((t+L)/D)-twoSided D L n t := by
    rw [←add_div,add_comm L t,residual,sub_mul,twoSided]
  have hi' := remainder_int D (L/D) n
  have hj : Integrable (twoSided D L n) volume := by
    apply (hi.sub hi').congr
    filter_upwards with t
    dsimp only [Pi.sub_apply]
    rw [hf,sub_sub_cancel]
  have e₁ : V D L 1 n = ∫ t in Ioi (0:ℝ), twoSided D L n t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [flank,twoSided,lap,abs_of_pos (show 0 < t from ht),one_mul,show -(1/2*t)= -t/2 by ring]
  have e₂ : V D L (-1) n = ∫ t in Iic (0:ℝ), twoSided D L n t := by
    rw [←show (-(0:ℝ))=0 by simp,←integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [flank,twoSided,lap,abs_neg,abs_of_pos (show 0 < t from ht),neg_one_mul,
      show -(1/2*t)= -t/2 by ring]
  simp_rw [remainder,hf]
  rw [integral_sub hi hj,e₁,e₂,add_assoc,add_comm (∫ t in Iic (0:ℝ), twoSided D L n t),
    ←compl_Ioi,integral_add_compl measurableSet_Ioi hj,sub_add_cancel]
  rfl

def proposed (D L : ℝ) (n depth : ℕ) :=
  correction D (L/D) n depth + V D L (-1) n + V D L 1 n

theorem center_bound {D : ℝ} (hD : 0 < D) (L : ℝ) (n depth : ℕ) (hp : 0 < depth) :
    |center D L n-proposed D L n depth| ≤ radius D n (2*depth) := by
  rw [split,proposed,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,←correction_eq]
  exact residual_error hD _ _ _ (by omega)

#print axioms center_bound
end AppendixE.Series.Thermal
