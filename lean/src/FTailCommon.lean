import FTail

/-! The same recurrence test works for either absolute values or coefficient
norms. Only a bound on two consecutive terms is needed at the cutoff. -/
noncomputable section
namespace AppendixF.Tail
open Real AppendixE.Series AppendixE.Series.Thermal
set_option maxHeartbeats 2500000

variable {f : ℕ → ℝ} {a b : ℝ} {n k : ℕ}

def Concludes (v : ℕ → ℝ) (n : ℕ) (α β : ℝ) : Prop :=
  Summable v ∧ (∑' i, v (i+(n+1))) ≤ ((α+β)*v n + β*v (n-1))/(1-α-β)

theorem scalar (a b : ℝ) : Rec (fun j => |P a b j|) |a| |b| := by
  refine ⟨fun _ => abs_nonneg _,fun j => ?_⟩
  change ((j:ℝ)+2)*|P a b (j+2)| ≤ |a| * |P a b (j+1)|+|b| * |P a b j|
  rw [P,abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)+2),mul_div_cancel₀ _ (by positivity)]
  simpa only [abs_mul] using abs_add_le (a*P a b (j+1)) (b*P a b j)

theorem normed {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (r s : R) (q : ℕ → R)
    (h : ∀ j : ℕ, ((j:ℝ)+2) • q (j+2) = r*q (j+1)+s*q j) :
    Rec (fun j => ‖q j‖) ‖r‖ ‖s‖ := by
  refine ⟨fun _ => norm_nonneg _,fun j => ?_⟩
  have he := congrArg norm (h j)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (j:ℝ)+2)] at he
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem plain (h : Rec f a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hs : a/(n+1:ℝ)+b/(n+1:ℝ)<1) :
    Concludes f n (a/(n+1:ℝ)) (b/(n+1:ℝ)) := by
  refine major h.1 (by positivity) (by positivity) hs hn ?_
  intro i hi
  have hl : (n:ℝ)+1 ≤ (i:ℝ)+2 := by exact_mod_cast (show n+1 ≤ i+2 by omega)
  have ht := (mul_le_mul_of_nonneg_right hl (h.1 (i+2))).trans (h.2 i)
  field_simp
  linarith only [ht]

def moments (f : ℕ → ℝ) (k j : ℕ) := f j * μ (j+k)

theorem weighted_step (h : Rec f a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n k i : ℕ) (hi : n ≤ i+1) :
    moments f k (i+2) ≤ U a n k * moments f k (i+1) + W b n k * moments f k i := by
  have nn (j : ℕ) : 0 ≤ moments f k j := mul_nonneg (h.1 _) (mu_nn _)
  have hl : (n:ℝ)+1 ≤ (i:ℝ)+2 := by exact_mod_cast (show n+1 ≤ i+2 by omega)
  have h₁ : a*√((i:ℝ)+2+k)/(i+2:ℝ) ≤ U a n k := by
    rw [U,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound₁ (by positivity) hl (by positivity)) ha
  have h₂ : b*((i:ℝ)+1+k)/(i+2:ℝ) ≤ W b n k := by
    rw [W,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb
    simpa only [show (n:ℝ)+1-1=(n:ℝ) by ring,show (i:ℝ)+2-1=(i:ℝ)+1 by ring]
      using bound₂ (k:=(k:ℝ)) (by positivity) hl
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h₁ (nn (i+1)))
    (mul_le_mul_of_nonneg_right h₂ (nn i)))
  have hs := mu_ratio (i+1+k)
  rw [show i+1+k+1=i+2+k by omega] at hs
  push_cast at hs
  rw [show (i:ℝ)+1+k+1=(i:ℝ)+2+k by ring] at hs
  have he : μ (i+2+k) = ((i:ℝ)+1+k)*μ (i+k) := by
    rw [show i+2+k=i+k+2 by omega,mu_step]
    push_cast
    ring
  unfold moments
  have hd := mul_le_mul_of_nonneg_right (h.2 i) (mu_nn (i+2+k))
  have hd' := mul_le_mul_of_nonneg_left hs (mul_nonneg ha (h.1 (i+1)))
  field_simp
  linarith only [hd,hd',congrArg (fun t => b*f i*t) he]

def beta (b : ℝ) (n k : ℕ) := b*max 1 (((n:ℝ)+k)/(n+1:ℝ))

theorem beta_eq (b : ℝ) (n k : ℕ) : beta b n k = W b n k := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  unfold beta W
  rw [mul_div_assoc,← max_div_div_right hp.le,div_self hp.ne']

theorem with_moments (h : Rec f a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hs : U a n k + beta b n k < 1) :
    Concludes (moments f k) n (U a n k) (beta b n k) := by
  rw [beta_eq] at hs ⊢
  exact major (fun j => mul_nonneg (h.1 j) (mu_nn _)) (by unfold U; positivity)
    (by unfold W; positivity) hs hn (weighted_step h ha hb n k)

#print axioms plain
#print axioms with_moments
end AppendixF.Tail
