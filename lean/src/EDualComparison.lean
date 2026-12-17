import EDualUpper
import EDualLowData
import EOddsETests

/-! Identify both normalized derivatives and apply one common
comparison to the twenty-four upper bounds. -/
noncomputable section
namespace AppendixE.Dual
open Real Set MeasureTheory End.Heat Odds Odds.Arc AppendixA
set_option maxHeartbeats 4200000
set_option maxRecDepth 9700
variable {d L h d₀ : ℝ} {p : Params} {a : Odds.Arc.Local}

def I (P : ℝ → ℝ → ℝ) (d L : ℝ) := d*(∫ y, P d y*W d L y)

theorem int₂ (d : ℝ) : Integrable (fun y => p₂ d y*phi y) volume := by
  convert (Free.centered (-d) (-1) d (-1) 0).1 using 1
  funext y;unfold p₂ Free.quartic;ring

theorem int₃ (d : ℝ) : Integrable (fun y => p₃ d y*phi y) volume := by
  convert (Free.centered 3 (-3*d) 0 d (-1)).1 using 1
  funext y;unfold p₃ Free.quartic;ring

theorem derive (d L : ℝ) :
    deriv (alpha d) L = -(I p₂ d L)/2 ∧ deriv (beta d) L = -(I p₃ d L)/6 := by
  have he (x : ℝ) : w₁ d L x = -W d L x := by
    have hv : 0 < ratio d L x := exp_pos _
    rw [w₁,W,q,frac,w]
    field_simp
  rw [(alpha_two d L).first.deriv,(beta_two d L).first.deriv]
  simp_rw [he,mul_neg,integral_neg]
  unfold I
  constructor <;> ring

structure OK (a : Odds.Arc.Local) (d₀ : ℝ) : Prop where
  k : 0 < a.K
  eq : a.K = a.d^2*(∫ y, kernel a.d a.L y)
  sigma : a.σ = Odds.sigma d₀ a.d a.L
  small : |a.L| ≤ d₀
  range : 5.8 ≤ d₀ ∧ d₀ ≤ a.d ∧ a.d ≤ 8.26
  side : |a.L| ≤ a.d*(a.d/2-2.2)

theorem low_bound (h : OK a d₀) : 0 ≤ a.e ∧ -1 ≤ a.g := by
  obtain ⟨hm,hx,hy⟩ := h.range
  have hd := hm.trans hx
  have hp : 0 < a.d := by linarith
  have ha := valid_low checkfirstL2 checklastL2 hd hy h.side (fun x hl hu => (middle hd hy hl hu).1)
  have hb := valid_low checkfirstL3 checklastL3 hd hy h.side (fun x hl hu => (middle hd hy hl hu).2)
  have h₁ := integrate ha (show Integrable (fun x => -p₂ a.d x*phi x) volume by
    simp_rw [neg_mul];exact (int₂ _).neg) (corr_mod _) (corr_deriv _)
  have h₂ := integrate hb (show Integrable (fun x => -p₃ a.d x*phi x) volume by
    simp_rw [neg_mul];exact (int₃ _).neg) (corr_mod _) (corr_deriv _)
  simp only [neg_mul,integral_neg] at h₁ h₂
  have h₃ : 0 ≤ I p₂ a.d a.L := by
    unfold I
    exact mul_nonneg hp.le (by linarith only [h₁])
  have h₄ : -6*a.K ≤ I p₃ a.d a.L := by
    rw [h.eq,I];linarith only [mul_le_mul_of_nonneg_left h₂ hp.le]
  have hσ : 0 < a.σ := by rw [h.sigma];exact Odds.sigma_pos hp (by linarith) a.L
  have hσ' := (le_of_eq h.sigma).trans (sigma_le hm hx h.small)
  rw [Odds.Arc.Local.e,Odds.Arc.Local.g,(derive _ _).1,(derive _ _).2,le_div_iff₀ h.k,le_div_iff₀ h.k]
  exact ⟨by linarith only [mul_nonneg hσ.le h₃],by
    linarith only [mul_le_mul_of_nonneg_left h₄ hσ.le,mul_le_mul_of_nonneg_right hσ' h.k.le]⟩

structure Input (p : Params) (h : ℝ) : Prop where
  offset : 0 ≤ p.A
  multiple : 0 ≤ p.C
  width : 0 < p.τ
  inside : p.τ < p.v
  slope : 0.5 ≤ p.t
  first : h ≤ p.a*(p.v-p.a/2)
  next : 0 ≤ p.v+(p.t-1)*p.a

theorem upper_bound (ht : p.Tested) (hi : Input p h) (ha : OK a p.a)
    (hu : a.d ≤ p.b) (hl : a.L ≤ h) (hp : 0 ≤ p.l)
    (hf : Integrable (fun x => p.poly a.d x*phi x) volume) :
    a.σ*I p.poly a.d a.L ≤ p.l*a.K := by
  obtain ⟨h₀,hd,_⟩ := ha.range
  have h₁ : 0 < p.a := by linarith
  have h₂ := h₁.trans_le hd
  have he : p.Use a.d a.L := by
    refine ⟨hd,hu,h₀.trans hd,by linarith only [(abs_le.mp ha.side).1],?_,
      hi.offset,hi.multiple,hi.width,?_⟩
    · unfold Params.upper
      linarith only [hl,hi.first,mul_nonneg hi.next (sub_nonneg.mpr hd),
        mul_nonneg (sub_nonneg.mpr hi.slope) (sq_nonneg (a.d-p.a))]
    unfold Params.upper
    linarith only [hi.inside,mul_nonneg (show 0 ≤ p.t by linarith [hi.slope]) (sub_nonneg.mpr hd)]
  have hh := integrate (Params.bound ht he) hf (p.test_mod _) (p.test_deriv _)
  have h₃ : I p.poly a.d a.L ≤ p.price a.d*a.K := by
    rw [I,ha.eq];linarith only [mul_le_mul_of_nonneg_left hh h₂.le]
  have hσ : 0 < a.σ := by rw [ha.sigma]; exact Odds.sigma_pos h₂ h₁ a.L
  have hv := (le_of_eq ha.sigma).trans (sigma_cube h₀ hd ha.small)
  apply (mul_le_mul_of_nonneg_left h₃ hσ.le).trans
  apply (mul_le_mul_of_nonneg_right hv (mul_nonneg (show 0 ≤ p.price a.d by
    unfold Params.price;positivity) ha.k.le)).trans
  unfold Params.price
  exact le_of_eq (by field_simp)

#print axioms low_bound
#print axioms upper_bound
end AppendixE.Dual
