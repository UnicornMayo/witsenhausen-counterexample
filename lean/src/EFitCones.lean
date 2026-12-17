import EFitBase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp

/-! Dual Gaussian mixing. Positivity against each centered Gaussian is
preserved on multiplying by a reciprocal quadratic. -/
noncomputable section
namespace AppendixE.Fit.Mixture
open MeasureTheory Filter Set Real Function
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {f ψ : ℝ → ℝ}
def Test (ψ f : ℝ → ℝ) :=
  ∀ a : ℝ, 0 ≤ a → 0 ≤ ∫ x, exp (-a*ψ x^2)*f x
def rat (ψ : ℝ → ℝ) (b x : ℝ) := (1+b*ψ x^2)⁻¹

theorem rat_int {b : ℝ} (hb : 0 ≤ b) (hm : Measurable ψ) (hi : Integrable f volume) :
    Integrable (fun x => rat ψ b x*f x) volume := by
  refine hi.bdd_mul (c:=1) (show Measurable (rat ψ b) by unfold rat;fun_prop).aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  unfold rat
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

theorem weighted_int {a : ℝ} (ha : 0 ≤ a) (hm : Measurable ψ) (hi : Integrable f volume) :
    Integrable (fun x => exp (-a*ψ x^2)*f x) volume := by
  refine hi.bdd_mul (c:=1) (show Measurable (fun x => exp (-a*ψ x^2)) by fun_prop).aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))

theorem rat_step {b : ℝ} (hb : 0 ≤ b) (hm : Measurable ψ)
    (hf : Measurable f) (hi : Integrable f volume) (ht : Test ψ f) :
    Test ψ (fun x => rat ψ b x*f x) := by
  intro a ha
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (u x : ℝ) := exp (-u) * (exp (-(a+b*u)*ψ x^2)*f x)
  have hu : ∀ᵐ u ∂μ, 0 ≤ u := (ae_restrict_mem measurableSet_Ioi).mono fun _ h => le_of_lt h
  have hi' : Integrable (uncurry F) (μ.prod volume) := by
    have hh : Integrable (fun u => exp (-u)) μ := integrableOn_exp_neg_Ioi 0
    have hM : Measurable (uncurry F) := by unfold uncurry F; fun_prop
    apply (hh.mul_prod hi).mono hM.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=volume)).ae hu] with p hp
    simp only [uncurry,F,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    have h : 0 ≤ a + b*p.1 := add_nonneg ha (mul_nonneg hb hp)
    have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h)
      (sq_nonneg (ψ p.2)))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) he) (exp_pos _).le
  have h : 0 ≤ ∫ u, (∫ x, F u x) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hu] with u h
    unfold F;rw [integral_const_mul]
    exact mul_nonneg (exp_pos _).le (ht _ (add_nonneg ha (mul_nonneg hb h)))
  have he (x : ℝ) : (∫ u, F u x ∂μ) = exp (-a*ψ x^2)*(rat ψ b x*f x) := by
    have eq : (fun u => F u x) = (fun u => exp (-(1+b*ψ x^2)*u) * (exp (-a*ψ x^2)*f x)) := by
      ext u
      unfold F
      rw [←mul_assoc,←exp_add,←mul_assoc,←exp_add]
      ring_nf
    rw [eq,integral_mul_const]
    unfold μ rat
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity))]
    rw [mul_zero,exp_zero,neg_div_neg_eq];ring
  rw [integral_integral_swap hi'] at h
  simpa only [he] using h

#print axioms rat_step
end AppendixE.Fit.Mixture

end


/-! The hyperbolic cosine product as the odd factors of Euler's sine product. -/
noncomputable section
namespace AppendixE.Fit.Mixture
open Filter Topology Real Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def factor (z : ℝ) (j : ℕ) := 1 + z^2 / (π^2 * ((j:ℝ)+1)^2)
def allProd (z : ℝ) (n : ℕ) := ∏ j ∈ range n, factor z j
def oddProd (z : ℝ) (n : ℕ) := ∏ j ∈ range n, factor z (2*j)

theorem fpos (z : ℝ) (j : ℕ) : 1 ≤ factor z j := by
  unfold factor; exact le_add_of_nonneg_right (by positivity)

theorem full (z : ℝ) : Tendsto (fun n => z*allProd z n) atTop (𝓝 (sinh z)) := by
  let w := (z:ℂ)*Complex.I/(π:ℂ)
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have he : (π:ℂ)*w = z*Complex.I := mul_div_cancel₀ _ hp
  have e (j : ℕ) : 1 - w^2 / ((j:ℂ)+1)^2 = (factor z j:ℂ) := by
    unfold w factor
    push_cast
    rw [div_pow,mul_pow,Complex.I_sq]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have h := Complex.tendsto_euler_sin_prod w
  simp only [he,e,Complex.sin_mul_I] at h
  have hh := Complex.continuous_im.continuousAt.tendsto.comp h
  simp only [Function.comp_def,← Complex.ofReal_prod,← Complex.ofReal_sinh] at hh
  simpa only [allProd,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
     Complex.I_re,mul_zero,zero_mul,mul_one,add_zero,zero_add] using hh

theorem split (z : ℝ) (n : ℕ) :
    allProd z (2*n) = oddProd z n * allProd (z/2) n := by
  induction n with
  | zero => simp [allProd,oddProd]
  | succ n ih =>
    have h : factor z (2*n+1) = factor (z/2) n := by
      unfold factor
      push_cast
      rw [show 2*(n:ℝ)+1+1 = 2*((n:ℝ)+1) by ring,mul_pow]
      field_simp
    unfold allProd oddProd at *
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,h,prod_range_succ,prod_range_succ]
    ring

theorem odd (z : ℝ) : Tendsto (oddProd z) atTop (𝓝 (cosh (z/2))) := by
  by_cases hz : z = 0
  · rw [hz,show oddProd 0 = fun _ => 1 by ext n;simp [oddProd,factor],zero_div,cosh_zero]
    exact tendsto_const_nhds
  have hu : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun _ h => by omega)
  have hh := (full z).comp hu
  have hn : sinh (z/2) ≠ 0 := sinh_ne_zero.mpr (by exact div_ne_zero hz (by norm_num))
  have he : sinh z / (2*sinh (z/2)) = cosh (z/2) := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) hn)]
    exact (show sinh z = 2*sinh (z/2)*cosh (z/2) by rw [← sinh_two_mul];ring_nf).trans
      (mul_comm _ _)
  rw [←he]
  refine (hh.div ((full (z/2)).const_mul 2) (mul_ne_zero (by norm_num) hn)).congr (fun n => ?_)
  have hp : 0 < allProd (z/2) n := prod_pos fun j _ => lt_of_lt_of_le (by norm_num) (fpos _ _)
  change (z*allProd z (2*n))/(2*(z/2*allProd (z/2) n)) = oddProd z n
  rw [split]
  field_simp

theorem bounded (z : ℝ) (n : ℕ) : 1 ≤ oddProd z n :=
  Finset.one_le_prod (fun j _ => fpos z (2*j))

#print axioms odd
end AppendixE.Fit.Mixture

end


/-! Gaussian mixing in dual form, with no random series. -/
noncomputable section
namespace AppendixE.Fit.Mixture
open MeasureTheory Filter Topology Real Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {f ψ : ℝ → ℝ}
def K (t : ℝ) := (2*cosh (t/2))⁻¹

theorem Kpos (t : ℝ) : 0 < K t := inv_pos.mpr (mul_pos (by norm_num) (cosh_pos _))
theorem Kle (t : ℝ) : K t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [one_le_cosh (t/2)])

theorem parts (hm : Measurable ψ) (hf : Measurable f)
    (hi : Integrable f volume) (ht : Test ψ f) (n : ℕ) :
    Measurable (fun x => (oddProd (ψ x) n)⁻¹*f x) ∧
    Integrable (fun x => (oddProd (ψ x) n)⁻¹*f x) volume ∧
    Test ψ (fun x => (oddProd (ψ x) n)⁻¹*f x) := by
  induction n with
  | zero => simpa [oddProd] using And.intro hf (And.intro hi ht)
  | succ n ih =>
    let b : ℝ := (π^2*((↑(2*n:ℕ):ℝ)+1)^2)⁻¹
    have hb : 0 ≤ b := by unfold b; positivity
    have eq : (fun x => (oddProd (ψ x) (n+1))⁻¹*f x) =
        (fun x => rat ψ b x*((oddProd (ψ x) n)⁻¹*f x)) := by
      ext x
      unfold oddProd rat b
      rw [prod_range_succ,mul_inv_rev,factor,div_eq_mul_inv,mul_comm ((ψ x)^2),mul_assoc]
    rw [eq]
    exact ⟨(show Measurable (rat ψ b) by unfold rat;fun_prop).mul ih.1,
      rat_int hb hm ih.2.1,rat_step hb hm ih.1 ih.2.1 ih.2.2⟩

theorem step (hm : Measurable ψ) (hf : Measurable f)
    (hi : Integrable f volume) (ht : Test ψ f) :
    Test ψ (fun x => K (ψ x)*f x) := by
  intro a ha
  let g := fun x => exp (-a*ψ x^2)
  let F := fun n x => g x*((oddProd (ψ x) n)⁻¹*f x)
  let G := fun x => g x*((cosh (ψ x/2))⁻¹*f x)
  have hg : Measurable g := by unfold g;fun_prop
  have ih := weighted_int ha hm hi
  have h : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, G x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x*f x‖)
      (fun n => (hg.mul (parts hm hf hi ht n).1).aestronglyMeasurable)
      ih.norm (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · unfold F
      rw [mul_left_comm,norm_mul]
      have hh := bounded (ψ x) n
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hh)
    exact (((odd (ψ x)).inv₀ (cosh_pos _).ne').mul_const (f x)).const_mul (g x)
  have hn := ge_of_tendsto h (Eventually.of_forall fun n => (parts hm hf hi ht n).2.2 a ha)
  have he (x : ℝ) : exp (-a*ψ x^2)*(K (ψ x)*f x) = (1/2)*G x := by
    unfold K G g; ring
  simp_rw [he,integral_const_mul]
  exact mul_nonneg (by norm_num) hn

theorem transfer (hm : Measurable ψ) (hf : Measurable f)
    (hi : Integrable f volume) (ht : Test ψ f) (l : ℕ) :
    0 ≤ ∫ x, K (ψ x)^l*f x := by
  have h : ∀ k : ℕ, Test ψ (fun x => K (ψ x)^k*f x) := by
    intro k
    induction k with
    | zero => simpa using ht
    | succ k ih =>
      have hi' : Integrable (fun x => K (ψ x)^k*f x) volume := by
        refine hi.bdd_mul (c:=1) (show Measurable (fun x => K (ψ x)^k) by unfold K;fun_prop).aestronglyMeasurable ?_
        refine .of_forall fun x => ?_
        rw [Real.norm_of_nonneg (pow_nonneg (Kpos _).le _)]
        exact pow_le_one₀ (Kpos _).le (Kle _)
      simp_rw [pow_succ',mul_assoc]
      exact step hm (by unfold K;fun_prop) hi' ih
  simpa using h l 0 le_rfl

#print axioms transfer
end AppendixE.Fit.Mixture
