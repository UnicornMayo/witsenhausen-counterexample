import ContactBound
import NormalTail

/-! D.1. Gaussian integration of the degree-seven test. The signed
derivative identity is the only report-dependent input. -/

open Real MeasureTheory NormalTail
namespace Contact
noncomputable section

structure Eval (f : ℝ → ℝ) (v : ℝ) : Prop where
  int : Integrable f
  val : (∫ x, f x) = v

namespace Eval
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem add (hf : Eval f a) (hg : Eval g b) : Eval (fun x => f x+g x) (a+b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int,hf.val,hg.val]⟩

theorem sub (hf : Eval f a) (hg : Eval g b) : Eval (fun x => f x-g x) (a-b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int,hf.val,hg.val]⟩

theorem smul (hf : Eval f a) (c : ℝ) : Eval (fun x => c*f x) (c*a) :=
  ⟨hf.int.const_mul c, by rw [integral_const_mul,hf.val]⟩

theorem convert (hf : Eval f a) (he : ∀ x, f x = g x) (ha : a = b) : Eval g b :=
  by rwa [← ha,← funext he]
end Eval

def shifted (s : ℝ) (j : ℕ) (x : ℝ) := x^j*φ (x-s)

theorem int_shifted (s : ℝ) (j : ℕ) : Integrable (shifted s j) := by
  have hi (k i : ℕ) : Integrable (fun x => (x+s)^k * NormalTail.raw i x) := by
    induction k generalizing i with
    | zero => simpa using int_raw i
    | succ k ih =>
      have hs : (fun x => (x+s)^(k+1)*NormalTail.raw i x) =
          (fun x => (x+s)^k*NormalTail.raw (i+1) x+s*((x+s)^k*NormalTail.raw i x)) := by
        ext x; unfold NormalTail.raw; rw [pow_succ, pow_succ x i]; ring
      rw [hs]
      exact (ih (i+1)).add ((ih i).const_mul s)
  have ht := (hi j 0).comp_sub_right s
  simp only [NormalTail.raw,pow_zero,one_mul,sub_add_cancel] at ht
  exact ht

theorem recurrence (s : ℝ) (j : ℕ) :
    (∫ x, shifted s (j+1) x) =
      j*(∫ x, shifted s (j-1) x)+s*(∫ x, shifted s j x) := by
  have hd (x : ℝ) : HasDerivAt (shifted s j)
      ((j : ℝ)*shifted s (j-1) x+s*shifted s j x-shifted s (j+1) x) x := by
    have hp := (phi_deriv (x-s)).comp x ((hasDerivAt_id' x).sub_const s)
    have h := ((hasDerivAt_id' x).pow j).mul hp
    exact h.congr_deriv (by simp only [Function.comp_apply,shifted,pow_succ,Pi.pow_apply]; ring)
  have hj := (int_shifted s (j-1)).const_mul (j : ℝ)
  have hk := (int_shifted s j).const_mul s
  have hb : Integrable (fun x => (j : ℝ)*shifted s (j-1) x+s*shifted s j x) := hj.add hk
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hb.sub (int_shifted s (j+1))) (int_shifted s j)
  rw [integral_sub hb (int_shifted s (j+1)),integral_add hj hk,integral_const_mul,
    integral_const_mul] at h
  linarith

theorem eval_raw (s : ℝ) (j : ℕ) (hj : j ≤ 16) :
    Eval (shifted s j) (Contact.raw s j) := by
  refine ⟨int_shifted s j, ?_⟩
  induction j using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨h0,h1,hh⟩ := raw_spec s
    cases n with
    | zero =>
      simp only [shifted,pow_zero,one_mul,h0]
      rw [integral_sub_right_eq_self]
      unfold φ c
      rw [integral_const_mul,integral_gaussian]
      exact one_div_mul_cancel (by positivity)
    | succ n =>
      rw [recurrence,ih n (by omega) (by omega)]
      cases n with
      | zero => simp only [Nat.cast_zero,zero_mul,zero_add,h0,h1,mul_one]
      | succ n =>
        rw [ih (n+1-1) (by omega) (by omega), hh n (by omega)]
        simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
        ring

def Weighted (g : ℝ → ℝ) (m : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ (j : ℕ), j ≤ n → Eval (fun x => x^j*g x) (m j)

theorem test_moments {g : ℝ → ℝ} {m : ℕ → ℝ} {n : ℕ} (t : ℝ)
    (h : Weighted g m (n+7)) :
    Weighted (fun x => probe t x*g x) (timesQ t m) n := by
  intro i hi
  have u := (((((h i (by omega)).smul (53*t/100)).add
    ((h (i+1) (by omega)).smul ((54+14*t^2)/100))).sub
    ((h (i+3) (by omega)).smul (1/12))).add
    ((h (i+5) (by omega)).smul (1/200))).sub ((h (i+7) (by omega)).smul (1/10000))
  apply u.convert
  · intro x; unfold probe; simp only [pow_add]; ring
  · unfold timesQ; ring

theorem test_all (s t : ℝ) :
    Weighted (fun x => φ (x-s)) (Contact.raw s) 16 ∧
    Weighted (fun x => probe t x*φ (x-s)) (first t s) 9 ∧
    Weighted (fun x => probe t x*(probe t x*φ (x-s))) (second t s) 2 := by
  have h : Weighted (fun x => φ (x-s)) (Contact.raw s) 16 := eval_raw s
  have he := test_moments (n := 9) t h
  exact ⟨h,he,test_moments (n := 2) t he⟩
theorem quadratic {g : ℝ → ℝ} {m : ℕ → ℝ} {n : ℕ} (h : Weighted g m n) (hn : 2 ≤ n)
    (a b c : ℝ) : Eval (fun x => (a+b*x+c*x^2)*g x) (a*m 0+b*m 1+c*m 2) := by
  apply ((((h 0 (by omega)).smul a).add ((h 1 (by omega)).smul b)).add
    ((h 2 (by omega)).smul c)).convert _ rfl
  intro x
  ring

def J0 (t x : ℝ) :=
  let b := weight t
  let q := probe t x
  t*(2*q+2*t*x*q-x*q^2) + 5/6*(-b-b*t*x-3*t*q+(2*b-3*t^2)*x*q+
    b*t*x^2*q+3*t*x*q^2-b*x^2*q^2)

def L0 (t x : ℝ) :=
  let b := weight t
  let q := probe t x
  t*(-2*b*q-3*t*q^2+b*x*q^2)+5/12*(b^2+2*b*(3*t*q-b*x*q)+
    9*t^2*q^2-6*t*b*x*q^2+b^2*x^2*q^2)

def R0 (t x : ℝ) := 5/12*(1+t*x-x*probe t x)^2

theorem eval_J (t : ℝ) : Eval (fun x => J0 t x * φ x) (J t) := by
  obtain ⟨h,g,l⟩ := test_all 0 t
  let b := weight t
  have f := ((quadratic h (by decide) (-5*b/6) (-5*b*t/6) 0).add
    (quadratic g (by decide) (-t/2) (5*b/3-t^2/2) (5*b*t/6))).add
    (quadratic l (by decide) 0 (3*t/2) (-5*b/6))
  apply f.convert
  · intro x; simp only [J0,b,sub_zero]; ring
  · simp only [J,b,(raw_spec 0).1,(raw_spec 0).2.1]; ring

theorem eval_L (t : ℝ) : Eval (fun x => L0 t x * φ (x-(-t))) (L t) := by
  obtain ⟨h,g,l⟩ := test_all (-t) t
  let b := weight t
  have f := ((quadratic h (by decide) (5*b^2/12) 0 0).add
    (quadratic g (by decide) (b*t/2) (-5*b^2/6) 0)).add
    (quadratic l (by decide) (3*t^2/4) (-3*t*b/2) (5*b^2/12))
  apply f.convert
  · intro x; simp only [L0,b]; ring
  · simp only [L,b,(raw_spec (-t)).1]; ring

theorem eval_R (t : ℝ) : Eval (fun x => R0 t x * φ (x-t)) (R t) := by
  obtain ⟨h,g,l⟩ := test_all t t
  have f := ((quadratic h (by decide) (5/12) (5*t/6) (5*t^2/12)).add
    (quadratic g (by decide) 0 (-5/6) (-5*t/6))).add
    (quadratic l (by decide) 0 0 (5/12))
  apply f.convert
  · intro x; unfold R0; ring
  · simp only [R,(raw_spec t).1]; ring

theorem point_identity (t x : ℝ) :
    major t x = J0 t x + ratio t x*L0 t x + R0 t x/ratio t x := by
  unfold major J0 L0 R0 testH coef
  have h : ratio t x ≠ 0 := (exp_pos _).ne'
  field_simp
  ring

theorem eval_shift (t : ℝ) : Eval (fun x => major t x * φ x) (J t+L t+exp (t^2)*R t) := by
  apply (((eval_J t).add (eval_L t)).add ((eval_R t).smul (exp (t^2)))).convert _ rfl
  intro x
  have he : φ (x-(-t)) = φ x*ratio t x := by
    unfold φ ratio
    rw [mul_assoc,← exp_add,show -(1/2)*(x-(-t))^2 = -(1/2)*x^2 + -(t*x+t^2/2) by ring]
  have hh : exp (t^2)*φ (x-t) = φ x/ratio t x := by
    unfold φ ratio
    rw [div_eq_mul_inv _ (exp (-(t*x+t^2/2))),← exp_neg,mul_left_comm (exp (t^2)) c,
      mul_assoc c,← exp_add,← exp_add]
    ring_nf
  rw [point_identity,he,mul_left_comm (exp (t^2)),hh]
  ring

def normal : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (φ x))

theorem evaluated (t : ℝ) :
    Integrable (major t) normal ∧
    (∫ x, major t x ∂normal) = J t+L t+exp (t^2)*R t := by
  have h : Measurable (fun x => ENNReal.ofReal (φ x)) := by unfold φ; fun_prop
  have h' : (fun x => (ENNReal.ofReal (φ x)).toReal • major t x) =
      (fun x => major t x * φ x) := by
    ext x
    rw [ENNReal.toReal_ofReal (phi_pos x).le,smul_eq_mul,mul_comm]
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (φ x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  unfold normal
  rw [integrable_withDensity_iff_integrable_smul' h h0,
    integral_withDensity_eq_integral_toReal_smul h h0,h']
  exact ⟨(eval_shift t).int,(eval_shift t).val⟩

theorem from_stationarity {f : ℝ → ℝ} {p z t : ℝ}
    (hi : Integrable (work t f) normal)
    (hs : t*z+(3+weight t)*t^2*p = 2*t^2 + ∫ x, work t f x ∂normal) :
    Data normal f t p z := ⟨hi,(evaluated t).1,hs,(evaluated t).2⟩
/-- After differentiating the risk at fixed observation, the report
appears only in these three ordinary Lebesgue integrals. -/
theorem risk_data {f : ℝ → ℝ} {p z t : ℝ}
    (cost0 : Eval (fun x => (f x)^2*φ (x+t)) p)
    (deriv0 : Eval (fun x => ((x+t)*(f x)^2-2*f x)*φ (x+t)) 0)
    (derivT : Eval (fun x => (x*(f x-t)^2-2*(f x-t))*φ x) z) :
    Data normal f t p z := by
  have hw : Eval (fun x => work t f x * φ x) (t*z+(3+weight t)*t^2*p-2*t^2) := by
    have h0 := eval_raw 0 0 (by decide)
    have h1 := eval_raw 0 1 (by decide)
    apply (((((derivT.smul t).add (cost0.smul ((3+weight t)*t^2))).sub
      (deriv0.smul (t*weight t))).sub (h1.smul (t^3))).sub (h0.smul (2*t^2))).convert
    · intro x
      have he : φ (x+t) = φ x*ratio t x := by
        unfold φ ratio
        rw [mul_assoc,← exp_add,show -(1/2)*(x+t)^2 = -(1/2)*x^2 + -(t*x+t^2/2) by ring]
      simp only [he,shifted,sub_zero,work,coef,testH]
      ring
    · rw [(raw_spec 0).1,(raw_spec 0).2.1]
      ring
  have h : Measurable (fun x => ENNReal.ofReal (φ x)) := by unfold φ; fun_prop
  have h' : (fun x => (ENNReal.ofReal (φ x)).toReal • work t f x) =
      (fun x => work t f x * φ x) := by
    ext x
    rw [ENNReal.toReal_ofReal (phi_pos x).le,smul_eq_mul,mul_comm]
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (φ x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  apply from_stationarity
  · unfold normal
    rw [integrable_withDensity_iff_integrable_smul' h h0,h']
    exact hw.int
  · unfold normal
    rw [integral_withDensity_eq_integral_toReal_smul h h0,h',hw.val]
    ring

end
end Contact
