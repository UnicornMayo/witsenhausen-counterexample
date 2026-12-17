import EFitStripScalar
import EFitInvoice

/-! Core-interval mass and both density-ratio estimates. -/
noncomputable section
namespace AppendixE.Fit.Band
open Real MeasureTheory AppendixD Set End.Ref
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
variable {p q z x : ℝ}

theorem core (hl : 1.9 ≤ z-p) (hr : 1.9 ≤ q-z) :
    3.8*(γ z*exp (-1.9^2/50)) ≤ mass p q := by
  let c := γ z*exp (-1.9^2/50)
  let f (y : ℝ) := c*(1-z*(y-z)/25)
  let A (y : ℝ) := c*(y-z*(y-z)^2/50)
  have ha (y : ℝ) : HasDerivAt A (f y) y := by
    refine (((hasDerivAt_id' y).sub (((((hasDerivAt_id' y).sub_const z).pow 2).const_mul z).div_const
      50)).const_mul c).congr_deriv ?_
    unfold f; ring
  have hf : Continuous f := by unfold f;fun_prop
  have hh : ∀ y ∈ Icc (z-1.9) (z+1.9), f y ≤ γ y := by
    intro y hy
    have ht : (y-z)^2 ≤ 1.9^2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (by norm_num : 0 ≤ (1.9:ℝ))]
      exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    rw [gamma_ratio z y]
    unfold f c
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Force.gamma_pos _).le
    have he : 1-z*(y-z)/25 ≤ exp (-(z*(y-z)/25)) := by
      linarith only [add_one_le_exp (-(z*(y-z)/25))]
    refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp];linarith only [ht]
  have ht := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : z-1.9 ≤ z+1.9)
    (hf.intervalIntegrable _ _) (gammaCont.intervalIntegrable _ _) hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => ha y)
    (hf.intervalIntegrable _ _),←G_all] at ht
  change 3.8*c ≤ G q-G p
  unfold A at ht
  linarith only [ht,stateLaw.strict.monotone (show p ≤ z-1.9 by linarith),
    stateLaw.strict.monotone (show z+1.9 ≤ q by linarith)]

theorem density (hl : 1.9 ≤ z-p) (hr : 1.9 ≤ q-z) (x v : ℝ)
    (hv : (z^2-x^2+1.9^2)/50 ≤ v) :
    γ x ≤ mass p q * exp v / 3.8 := by
  have hh := mul_le_mul_of_nonneg_right (core hl hr) (exp_pos v).le
  rw [le_div_iff₀ (by norm_num)]
  apply le_trans _ hh
  rw [gamma_ratio z x,mul_comm _ (3.8:ℝ),mul_assoc,mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (Force.gamma_pos _).le
  exact exp_le_exp.mpr (by linarith)

def Raw (z m a q : ℝ) :=
  ∃ d F : ℝ, 0 < d ∧ (∀ y ∈ uIcc a q, γ y ≤ d) ∧
    (∀ y ∈ uIcc a q, |centeredSquare z y| ≤ F) ∧ F^2*d ≤ 0.00033*m

theorem Raw.strip {a m : ℝ} (h : Raw z m a q) :
    End.Strip G (centeredSquare z) m a q := by
  obtain ⟨d,F,hd,hg,hf,he⟩ := h
  exact ⟨d,F,hd,stateLaw.initial_of_bound hg,hf,he⟩

theorem Raw.mirror {a m : ℝ} (h : Raw z m a q) : Raw (-z) m (-a) (-q) := by
  obtain ⟨d,F,hd,hg,hf,he⟩ := h
  have hm (x : ℝ) (hx : x ∈ uIcc (-a) (-q)) : -x ∈ uIcc a q := by
    simp only [mem_uIcc] at hx ⊢
    rcases hx with h|h
    · exact .inr ⟨by linarith only [h.2],by linarith only [h.1]⟩
    exact .inl ⟨by linarith only [h.2],by linarith only [h.1]⟩
  refine ⟨d,F,hd,?_,?_,he⟩
  · intro x hx
    exact (gamma_sq (show (-x)^2 ≤ x^2 by rw [neg_sq])).trans (hg _ (hm _ hx))
  intro x hx
  have h := hf _ (hm _ hx)
  unfold centeredSquare at h ⊢
  rw [neg_u,show v (-z) x = -v z (-x) by simpa using neg_v z (-x),neg_sq]
  exact h

theorem mass_refl (p q : ℝ) : mass (-q) (-p) = mass p q := by
  have h := cash_mirror p q (fun _ => 1)
  simpa only [cash_fixed,one_mul] using h.symm

theorem raw {m a b t w : ℝ} (hz : |z| ≤ 26) (hk : |k z| ≤ 0.036) (hm : 0 < m)
    (hc : 4.56 ≤ t) (he : Rate t w)
    (h₁ : ∀ y ∈ uIcc a b, γ y ≤ m*exp w/3.8)
    (h₂ : ∀ y ∈ uIcc a b, (y-End.Ref.b z)^2 ≤ t) :
    Raw z m a b := by
  refine ⟨m*exp w/3.8,0.036^2*t,by positivity,h₁,?_,?_⟩
  · intro y hy
    have hh := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at hh
    have hh₁ := u_pos z
    have hh₂ := mul_le_mul hh (h₂ y hy) (sq_nonneg _) (by positivity)
    have hh₃ : u z ≤ 0.036^2*t := by
      rw [reference_square]
      exact (mul_le_mul_of_nonneg_left ((ref_var hz).trans hc) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hh (by linarith))
    unfold centeredSquare v
    rw [mul_pow]
    exact abs_le.mpr ⟨by linarith only [hh₃,mul_nonneg (sq_nonneg (k z)) (sq_nonneg (y-End.Ref.b z))],
      by linarith only [hh₁,hh₂]⟩
  unfold Rate at he
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 3.8)]
  linarith only [mul_le_mul_of_nonneg_right he hm.le]

#print axioms core
#print axioms raw
end AppendixE.Fit.Band
