import EFitLoopMoment
import Mathlib.Analysis.Real.Pi.Bounds

/-! A rational heat-tail test. The cap U may be chosen at any desired
precision, and is checked by squaring. The absolute Gaussian moments
are bounded by a rational two-step recurrence. -/
noncomputable section
namespace AppendixE.Fit.Loop
open Real Set Series Series.Thermal
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

variable {α : Type*} {C : Relation α} {a b u v t : α} {x y D d L ℓ : ℝ}
  {p s : ℕ → α} {n k : ℕ} {r : Caps} {c err : ℚ}

def muCap : ℕ → ℚ
  | 0 => 1
  | 1 => 79789/100000
  | i+2 => (i+1:ℚ)*muCap i

theorem capped (i : ℕ) : μ i ≤ (muCap i:ℝ) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [mu_zero,muCap]
  | one =>
    rw [mu_one,sqrt_le_iff]
    norm_num [muCap]
    rw [div_le_iff₀ pi_pos]
    linarith only [pi_gt_d6]
  | more i ih _ =>
    rw [mu_step,muCap]
    push_cast
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem root_cap : √(π/2) ≤ (125332:ℝ)/100000 := by
  rw [sqrt_le_iff];constructor
  · norm_num
  linarith only [pi_lt_d6]

def Caps.w (r : Caps) (n k : ℕ) := r.B*max ((n:ℚ)+1) ((n:ℚ)+k)/((n:ℚ)+1)
def Caps.Heat (r : Caps) (n k : ℕ) (c err : ℚ) :=
  let v := r.w n k
  0 < n ∧ 0 ≤ c ∧ r.A^2*((n:ℚ)+1+k) ≤ (c*((n:ℚ)+1))^2 ∧
    c+v < 1 ∧
    125332/100000*((c+v)*(r.last*muCap (n+k))+v*(r.old*muCap (n-1+k))) ≤ err*(1-c-v)

instance (r : Caps) (n k : ℕ) (c err : ℚ) : Decidable (r.Heat n k c err) := by
  unfold Caps.Heat;dsimp only;infer_instance

theorem Caps.Heat.clamps (he : r.Heat n k c err) :
    U r.A n k ≤ (c:ℝ) ∧ W r.B n k = (r.w n k:ℝ) ∧ (c:ℝ)+r.w n k < 1 := by
  have hp : (0:ℝ) ≤ c := by exact_mod_cast he.2.1
  have hi : (r.A:ℝ)^2*((n:ℝ)+1+k) ≤ ((c:ℝ)*((n:ℝ)+1))^2 := by exact_mod_cast he.2.2.1
  refine ⟨?_,?_,by exact_mod_cast he.2.2.2.1⟩
  · rw [U,div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,sq_sqrt (by positivity)]
  unfold W Caps.w
  push_cast
  rfl

theorem Caps.small (hx : C a x) (hy : C b y)
    (h : r.Valid C a b p n) (he : r.Heat n k c err) :
    Small x y r.A r.B n k :=
  ⟨h.1 _ hx,h.2.1 _ hy,lt_of_le_of_lt
    (add_le_add he.clamps.1 he.clamps.2.1.le) he.clamps.2.2,he.1⟩

theorem Caps.cost (tr : Trace C a b p n) (hx : C a x) (hy : C b y)
    (h : r.Valid C a b p n) (he : r.Heat n k c err) :
    tailCost r.A r.B r.last r.old n k ≤ (err:ℝ) := by
  have hp := (abs_nonneg _).trans (h.1 _ hx)
  have hq := (abs_nonneg _).trans (h.2.1 _ hy)
  have hl := (abs_nonneg _).trans (h.2.2.1 _ (tr.eval hx hy n le_rfl))
  have ho := (abs_nonneg _).trans (h.2.2.2 _ (tr.eval hx hy _ (Nat.sub_le _ 1)))
  have hu : 0 ≤ U r.A n k := by unfold U;positivity
  have hw : 0 ≤ W r.B n k := by unfold W;positivity
  have hw' := hw.trans_eq he.clamps.2.1
  have hu' := hu.trans he.clamps.1
  have hm : (125332:ℝ)/100000*(((c:ℝ)+r.w n k)*(r.last*(muCap (n+k):ℝ))+
      r.w n k*(r.old*(muCap (n-1+k):ℝ))) ≤ (err:ℝ)*(1-c-r.w n k) := by
    have hv := (Rat.cast_le (K:=ℝ)).mpr he.2.2.2.2
    push_cast at hv
    exact hv
  unfold tailCost wait
  have hd : 0 < 1-(c:ℝ)-r.w n k := by linarith only [he.clamps.2.2]
  apply le_trans _ ((div_le_iff₀ hd).mpr hm)
  rw [←mul_div_assoc]
  apply div_le_div₀ _ _ hd _
  · have hl' := (mu_nn (n+k)).trans (capped _)
    have ho' := (mu_nn (n-1+k)).trans (capped _)
    positivity
  · apply mul_le_mul root_cap _ _ (by positivity)
    · exact add_le_add (mul_le_mul (add_le_add he.clamps.1 he.clamps.2.1.le)
        (mul_le_mul_of_nonneg_left (capped _) hl) (mul_nonneg hl (mu_nn _)) (add_nonneg hu' hw'))
        (mul_le_mul he.clamps.2.1.le (mul_le_mul_of_nonneg_left (capped _) ho)
          (mul_nonneg ho (mu_nn _)) hw')
    exact add_nonneg (mul_nonneg (add_nonneg hu hw) (mul_nonneg hl (mu_nn _)))
      (mul_nonneg hw (mul_nonneg ho (mu_nn _)))
  linarith only [he.clamps.1,he.clamps.2.1]

#print axioms Caps.cost
#print axioms Caps.small
end AppendixE.Fit.Loop
