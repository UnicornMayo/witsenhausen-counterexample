import ESeriesHeatRec
/-! Probabilists' Hermite polynomials. We reuse the Gaussian derivatives
and exponential generating series of Appendix E. -/

noncomputable section
namespace AppendixF.Spread
open Real MeasureTheory Filter Topology AppendixA AppendixE.Series
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000


def HP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n+2 => Polynomial.X * HP (n+1) - Polynomial.C (n+1:ℝ) * HP n

theorem eval_HP (n : ℕ) (x : ℝ) : (HP n).eval x = H n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [HP,H]
  | one => simp [HP,H]
  | more n hn hm => rw [HP,H]; simp [hn,hm]

theorem dH (n : ℕ) (x : ℝ) : HasDerivAt (H (n+1)) ((n+1:ℝ)*H n x) x := by
  have h := (phi_pos x).ne'
  have e : H (n+1) = ψ (n+1) / phi := by
    ext t
    simp [ψ, mul_div_cancel_left₀ _ (phi_pos t).ne']
  rw [e]
  refine ((dpsi (n+1) x).div (Free.dphi x) h).congr_deriv ?_
  unfold ψ
  rw [H]
  field_simp
  ring

theorem poly_good (P : Polynomial ℝ) :
    Integrable (fun x => phi x * P.eval x) volume ∧
    Tendsto (fun x => phi x * P.eval x) (cocompact ℝ) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,mul_add]
    exact ⟨hp.1.add hq.1,by simpa only [add_zero] using hp.2.add hq.2⟩
  | monomial n a =>
    have e (x : ℝ) : phi x * ((Polynomial.monomial n) a).eval x = a * Free.basis n x := by
      rw [Polynomial.eval_monomial,Free.basis]; ring
    simp_rw [e]
    exact ⟨(Free.integ n).const_mul _,by simpa only [mul_zero] using (Free.vanish n).const_mul a⟩

theorem pair_good (n m : ℕ) :
    Integrable (fun x => ψ n x * H m x) volume ∧
    Tendsto (fun x => ψ n x * H m x) (cocompact ℝ) (𝓝 0) := by
  simpa only [Polynomial.eval_mul,eval_HP,ψ,mul_assoc] using poly_good (HP n * HP m)

theorem mean_zero (n : ℕ) : (∫ x, ψ (n+1) x) = 0 := by
  have v (j : ℕ) : Integrable (ψ j) volume ∧ Tendsto (ψ j) (cocompact ℝ) (𝓝 0) := by
    simpa only [H,mul_one] using pair_good j 0
  have h := integral_of_hasDerivAt_of_tendsto (f:=ψ n)
    (f':=fun x => -ψ (n+1) x) (dpsi n) (v (n+1)).1.neg
    ((v n).2.mono_left atBot_le_cocompact) ((v n).2.mono_left atTop_le_cocompact)
  simpa only [integral_neg,sub_self,neg_eq_zero] using h

theorem pair_step (n m : ℕ) :
    (∫ x, ψ (n+1) x*H (m+1) x) = (m+1:ℝ) * ∫ x, ψ n x*H m x := by
  have h (x : ℝ) : HasDerivAt (fun t => ψ n t * H (m+1) t)
      ((m+1:ℝ) * (ψ n x * H m x) - ψ (n+1) x * H (m+1) x) x := by
    exact ((dpsi n x).fun_mul (dH m x)).congr_deriv (by ring)
  have hg := (pair_good n m).1.const_mul (m+1:ℝ)
  have hi := (pair_good (n+1) (m+1)).1
  have hv := (pair_good n (m+1)).2
  have he := integral_of_hasDerivAt_of_tendsto
    (f:=fun t => ψ n t*H (m+1) t)
    (f':=fun t => (m+1:ℝ)*(ψ n t*H m t) - ψ (n+1) t*H (m+1) t) h
    (hg.sub hi) (hv.mono_left atBot_le_cocompact) (hv.mono_left atTop_le_cocompact)
  rw [integral_sub hg hi,integral_const_mul] at he
  linarith

theorem hermite_orthogonal (n m : ℕ) :
    (∫ x, ψ n x * H m x) = if n = m then (n.factorial:ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa [ψ,H,Free.basis] using Free.mass
    | succ m => simpa [ψ,H] using mean_zero m
  | succ n ih =>
    cases m with
    | zero => simpa [ψ,H] using mean_zero n
    | succ m =>
      rw [pair_step,ih]
      by_cases hn : n = m
      · subst m; simp [Nat.factorial_succ]
      · simp [hn]

theorem thermal_eq (x : ℝ) (n : ℕ) : Thermal.P x (-1) n = H n x / n.factorial := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Thermal.P,H]
  | one => simp [Thermal.P,H]
  | more n hn hm =>
    rw [Thermal.P,hn,hm,H,Nat.factorial_succ (n+1),Nat.factorial_succ n]
    push_cast
    have : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem generating (x w : ℝ) :
    HasSum (fun n => H n x / n.factorial * w^n) (exp (x*w-w^2/2)) := by
  apply Complex.hasSum_ofReal.mp
  simpa only [thermal_eq,Thermal.A,Complex.ofReal_exp,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_ofNat,
    Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,neg_div,sub_eq_add_neg]
    using Thermal.generating x (-1) w

#print axioms hermite_orthogonal
#print axioms generating
end AppendixF.Spread
