import EOddsExp13
import EOddsInputs

/-! The exponentials at the limiting gap and the lower bound for
the geometric mean of the two endpoint overlaps. -/
noncomputable section
namespace AppendixE.Odds.Arc.Scalar
open Real Intv
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500

variable {d t x y a b c g : ℝ} {p r : Params}

def A (d x : ℝ) := -(d/2+x/d)^2/2

theorem product (d t x : ℝ) :
    scaledK d x*scaledK t x = π/32*d*t*exp (A d x)*exp (A t x) := by
  unfold scaledK AppendixA.phi A
  have hp : 0 < π := pi_pos
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

theorem upperK (hd : 0 < d) (he : exp (A d x) ≤ a) (hb : 0 ≤ b)
    (hs : 3.141592653589794/32*d*d*a*a ≤ b^2) : scaledK d x ≤ b := by
  have hπ : π ≤ 3.141592653589794 := by linarith only [pi_lt_d20]
  have hπ' := pi_pos
  have h := div_le_div_of_nonneg_right hπ (by norm_num : (0:ℝ) ≤ 32)
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hd.le) hd.le
  have hh := mul_le_mul hv he (exp_pos _).le (by positivity)
  apply le_of_sq_le_sq _ hb
  rw [sq,product]
  exact (mul_le_mul hh he (exp_pos _).le (by have ha := (exp_pos _).trans_le he;positivity)).trans hs

theorem lowerK (hd : 1 ≤ d) (ht : 0 < t) (hg : 0 ≤ g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a ≤ exp (A d y)) (hf : b ≤ exp (A t y))
    (hs : 0.0025^2 ≤ (g*(1-1/d^2))^2*(3.141592653589793/32*d*t*a*b)) :
    0.0025 ≤ g*((1-1/d^2)*√(scaledK d y*scaledK t y)) := by
  have hd' : 0 < d := by linarith
  have hπ : 3.141592653589793 ≤ π := by linarith only [pi_gt_d20]
  have hπ' := pi_pos
  have h := div_le_div_of_nonneg_right hπ (by norm_num : (0:ℝ) ≤ 32)
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hd'.le) ht.le
  have ha' := mul_le_mul hv he ha (by positivity)
  have hb' := mul_le_mul ha' hf hb (by positivity)
  rw [←mul_assoc]
  have hp : 0 ≤ 1-1/d^2 := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (mul_nonneg (scaledK_pos hd' _).le (scaledK_pos ht _).le),product]
  exact hs.trans (mul_le_mul_of_nonneg_left hb' (sq_nonneg _))

structure Caps (d t x y : ℝ) (p r : Params) : Prop where
  k : scaledK d x ≤ val p.K
  gamma : (1+exp (-x))/800 ≤ val p.Γ
  g : 0.0025 ≤ val r.G*((1-1/d^2)*√(scaledK d y*scaledK t y))
  pos : 0 ≤ val r.G

theorem test (a b c : ℝ) (hd : 1 ≤ d) (ht : 0 < t) (hg : 0 ≤ val r.G)
    (ha : 0 < a) (he : 0 ≤ T (-(A d x))) (he' : 1 ≤ a*(T (-(A d x)))^32)
    (hk : 0 ≤ val p.K) (hs : 3.141592653589794/32*d*d*a*a ≤ (val p.K)^2)
    (hb : 0 ≤ b) (hf : 0 ≤ T (A d y)) (hf' : b ≤ (T (A d y))^32)
    (hc : 0 ≤ c) (hj : 0 ≤ T (A t y)) (hj' : c ≤ (T (A t y))^32)
    (hl : 0.0025^2 ≤ (val r.G*(1-1/d^2))^2*(3.141592653589793/32*d*t*b*c))
    (hx : 0 < 800*val p.Γ-1) (hu : 0 ≤ T x) (hu' : 1 ≤ (800*val p.Γ-1)*(T x)^32) :
    Caps d t x y p r := by
  refine ⟨upperK (by linarith only [hd]) (high ha he he') hk hs,?_,
    lowerK hd ht hg hb hc (low hf hf') (low hj hj') hl,hg⟩
  have h := high (x:=-x) hx (by rwa [neg_neg]) (by rwa [neg_neg])
  linarith only [h]

#print axioms test
end AppendixE.Odds.Arc.Scalar
