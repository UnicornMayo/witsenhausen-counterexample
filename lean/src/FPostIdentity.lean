import FPostFlux

/-! Posterior derivative identity and sharp diameter estimate for all
differentiable families whose members and first derivatives are continuous
multipliers preserving rapid decay. -/
noncomputable section
namespace AppendixF.Post
open MeasureTheory AppendixA AppendixE.Fit
set_option maxHeartbeats 2300000
variable {ι : Type*} [Fintype ι] (m s : ι → ℝ)

def correction (f : ι → ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (g m s) y * T m s f y ^ 2 + Var m s f y - Var m s (C s f) y

variable [Nonempty ι] (hm : ∀ i, 0 < m i)
include hm

theorem correction_good {f : ι → ℝ → ℝ} (hf : ∀ i, Nice (f i)) :
    Good (correction m s f) :=
  (((g_nice m s hm).der.mul ((T_nice m s hm hf).toGood.pow 2)).add
    (var_good m s hm (fun i => (hf i).toGood))).sub (var_good m s hm (C_good s hf))

theorem correction_le (f : ι → ℝ → ℝ) (y : ℝ) :
    correction m s f y ≤ cD s * T m s (fun i x => f i x ^ 2) y := by
  have a := mul_le_mul_of_nonneg_right (dg_le m s hm y) (sq_nonneg (T m s f y))
  have b := mul_le_mul_of_nonneg_right (show 1 ≤ cD s from le_max_left _ _)
    (var_nonneg m s hm f y)
  have c := var_nonneg m s hm (C s f) y
  unfold correction
  calc
    _ ≤ cD s * T m s f y ^ 2 + cD s * Var m s f y := by linarith only [a,b,c]
    _ = _ := by unfold Var; ring

theorem T_atom_zero {f : ι → ℝ → ℝ} (hf : ∀ i, Nice (f i)) :
    E (p m s) (fun y =>
      T m s (fun i x => deriv (f i) x ^ 2) y +
      T m s (fun i x => f i x ^ 2) y -
      T m s (fun i x => C s f i x ^ 2) y) = 0 := by
  let A := fun i x => deriv (f i) x ^ 2
  let B := fun i x => f i x ^ 2
  let R := fun i x => C s f i x ^ 2
  have hA (i : ι) : Good (A i) := (hf i).der.pow 2
  have hB (i : ι) : Good (B i) := (hf i).toGood.pow 2
  have hR (i : ι) : Good (R i) := (C_good s hf i).pow 2
  let F := fun i y => A i y + B i y - R i y
  have hF (i : ι) : Good (F i) := ((hA i).add (hB i)).sub (hR i)
  have he : T m s F = fun y => T m s A y + T m s B y - T m s R y := by
    ext y
    simp only [T_sum,F,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← he,E_T m s hm hF]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (atom_identity (s i) (hf i))

theorem identity {f : ι → ℝ → ℝ} (hf : ∀ i, Nice (f i)) :
    (∫ y, p m s y * deriv (T m s f) y ^ 2) =
      (∑ i, m i * ∫ y, phi (y-s i) * deriv (f i) y ^ 2) +
      ∫ y, p m s y * (deriv (g m s) y * T m s f y ^ 2 +
        Var m s f y - Var m s (C s f) y) := by
  let A := fun i x => deriv (f i) x ^ 2
  let B := fun i x => f i x ^ 2
  let R := fun i x => C s f i x ^ 2
  let L := fun y => deriv (T m s f) y ^ 2
  let M := fun y => L y + (1-deriv (g m s) y)*T m s f y^2 - T m s (C s f) y^2
  let N := fun y => T m s A y + T m s B y - T m s R y
  have hA (i : ι) : Good (A i) := (hf i).der.pow 2
  have hB (i : ι) : Good (B i) := (hf i).toGood.pow 2
  have hR (i : ι) : Good (R i) := (C_good s hf i).pow 2
  have hTA := T_good m s hm hA
  have hL : Good L := (T_nice m s hm hf).der.pow 2
  have hM : Good M :=
    (hL.add (((Good.const 1).sub (g_nice m s hm).der).mul
      ((T_nice m s hm hf).toGood.pow 2))).sub ((T_good m s hm (C_good s hf)).pow 2)
  have hN : Good N := (hTA.add (T_good m s hm hB)).sub (T_good m s hm hR)
  have eM : E (p m s) M = 0 := mix_identity m s hm hf
  have eN : E (p m s) N = 0 := T_atom_zero m s hm hf
  have he : (fun y => L y + N y) =
      (fun y => T m s A y + correction m s f y + M y) := by
    ext y
    dsimp only [M,N,B,R,correction,Var]
    ring
  have cp := p_cont m s
  have fp := p_flat m s
  have hc := correction_good m s hm hf
  have he' := congrArg (E (p m s)) he
  rw [E_add cp fp hL hN,E_add cp fp (hTA.add hc) hM,E_add cp fp hTA hc,eM,eN,
    add_zero,add_zero,E_T m s hm hA] at he'
  exact he'

theorem bound {f : ι → ℝ → ℝ} (hf : ∀ i, Nice (f i)) :
    Integrable (fun y => p m s y * deriv (T m s f) y ^ 2) volume ∧
    (∫ y, p m s y * deriv (T m s f) y ^ 2) ≤
      ∑ i, m i * ((∫ y, phi (y-s i) * deriv (f i) y ^ 2) +
        cD s * ∫ y, phi (y-s i) * f i y ^ 2) := by
  have hB (i : ι) : Good (fun y => f i y ^ 2) := (hf i).toGood.pow 2
  have h : E (p m s) (correction m s f) ≤
      E (p m s) (fun y => cD s * T m s (fun i x => f i x ^ 2) y) :=
    E_mono (p_cont m s) (p_flat m s) (fun y => (pos m s hm y).le)
      (correction_good m s hm hf) ((Good.const (cD s)).mul (T_good m s hm hB))
      (correction_le m s hm f)
  rw [E_mul,E_T m s hm hB,Finset.mul_sum] at h
  refine ⟨((T_nice m s hm hf).der.pow 2).int (p_cont m s) (p_flat m s),?_⟩
  rw [identity m s hm hf]
  refine (add_le_add (le_refl _) h).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold E
  ring

#print axioms identity
#print axioms bound
end AppendixF.Post
