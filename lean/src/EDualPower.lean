import EDualCells
import EFitLight

/-! Twice-differentiable one-sided cubic primitives, used in a
global first-derivative comparison. -/
noncomputable section
namespace AppendixE.Dual
open Real MeasureTheory Filter Set Topology Fit
set_option maxHeartbeats 2400000

def cube (x : ℝ) := (max x 0)^3
def dc (x : ℝ) := 3*(max x 0)^2

theorem cube_deriv (x : ℝ) : HasDerivAt cube (dc x) x := by
  have h (y : ℝ) : HasDerivAt (fun u => u^3) (3*y^2) y := by
    simpa using! (hasDerivAt_id' y).pow 3
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [dc,max_eq_right hx.le]
    norm_num
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [cube,max_eq_right (show y ≤ 0 from le_of_lt hy)]
  · subst x
    have ha : HasDerivWithinAt cube 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro y hy; simp [cube,max_eq_right (show y ≤ 0 from hy)]
      simp [cube]
    have hb : HasDerivWithinAt cube 0 (Ici 0) 0 := by
      have ht := h 0
      norm_num at ht
      apply ht.hasDerivWithinAt.congr
      · intro y hy; simp [cube,max_eq_left (show 0 ≤ y from hy)]
      simp [cube]
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ,dc,max_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero] using ha.union hb
  rw [dc,max_eq_left hx.le]
  apply (h x).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact congrArg (· ^ 3) (max_eq_left (show 0 ≤ y from le_of_lt hy))

theorem cube_mod {f : ℝ → ℝ} (h : Mod f) : Mod (fun x => cube (f x)) := by
  let i := fun x => if 0 ≤ f x then (1:ℝ) else 0
  have hi : Mod i := Mod.unit (fun x => by unfold i;split <;> norm_num)
    (fun x => by unfold i;split <;> norm_num)
  have he : (fun x => cube (f x)) = fun x => (f x)^3*i x := by
    funext x
    unfold i cube
    split
    · rename_i hh;rw [max_eq_left hh,mul_one]
    rename_i hh;rw [max_eq_right (le_of_not_ge hh)];ring
  rw [he]
  exact (h.pow 3).mul hi

namespace Params
variable (p : Params)
def test (d x : ℝ) := p.A + p.C*cube (x-p.upper d) - 2*cube (-x)
def test' (d x : ℝ) := p.C*dc (x-p.upper d) + 2*dc (-x)
theorem test_deriv (d x : ℝ) : HasDerivAt (p.test d) (p.test' d x) x := by
  have ha := (cube_deriv _).comp x ((hasDerivAt_id' x).sub_const (p.upper d))
  have hb := (cube_deriv _).comp x (hasDerivAt_id' x).neg
  refine (((ha.const_mul p.C).const_add p.A).sub (hb.const_mul 2)).congr_deriv ?_
  simp only [Pi.neg_apply,test']; ring
theorem test_mod (d : ℝ) : Mod (p.test d) := by
  have hn : Mod (fun x : ℝ => -x) := by
    simpa only [zero_sub] using (Mod.const 0).sub Mod.id
  exact ((Mod.const p.A).add ((Mod.const p.C).mul
    (cube_mod (Mod.id.sub (Mod.const (p.upper d)))))).sub ((Mod.const 2).mul (cube_mod hn))
end Params
#print axioms cube_deriv
end AppendixE.Dual
