import EFitLaw
import EFitLight

noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Topology Real AppendixA
set_option maxHeartbeats 1300000

variable {g h : ℝ → ℝ}

theorem Flat.add (hg : Flat g) (hh : Flat h) : Flat (fun x => g x + h x) := by
  intro n
  have ha := (hg n).add (hh n)
  rw [add_zero] at ha
  exact ha.congr fun x => (mul_add _ _ _).symm

theorem Flat.scale (hg : Flat g) (a : ℝ) : Flat (fun x => a*g x) := by
  simp_rw [mul_comm a]
  exact Mod.const a _ hg

theorem Flat.mono (hg : Flat g) (hi : ∀ x, |h x| ≤ g x) : Flat h := by
  intro n
  refine squeeze_zero_norm (a:=fun x => ‖x^n * g x‖) ?_ (by simpa using (hg n).norm)
  intro x
  rw [norm_mul,norm_mul,Real.norm_eq_abs (h x),Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_left ((hi x).trans (le_abs_self _)) (norm_nonneg _)

theorem Flat.affine (hg : Flat g) (d : ℝ) : Flat (fun x => g (x-d)) := by
  have hd : Tendsto (fun x : ℝ => x-d) (cocompact ℝ) (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    have h₁ : Tendsto (fun x : ℝ => x-d) atBot atBot :=
      tendsto_atBot.2 fun b => (eventually_le_atBot (b+d)).mono fun x hx => by linarith
    have h₂ : Tendsto (fun x : ℝ => x-d) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop (b+d)).mono fun x hx => by linarith
    exact (h₁.mono_right le_sup_left).sup (h₂.mono_right le_sup_right)
  intro n
  have hb := ((Mod.id.add (Mod.const d)).pow n _ hg).vanish.comp hd
  exact hb.congr fun x => by simp only [Function.comp_apply,sub_add_cancel,mul_comm]

theorem Flat.reverse (hg : Flat g) (d : ℝ) : Flat (fun x => g (d-x)) := by
  have hd : Tendsto (fun x : ℝ => d-x) (cocompact ℝ) (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    have h₁ : Tendsto (fun x : ℝ => d-x) atBot atTop :=
      tendsto_atTop.2 fun b => (eventually_le_atBot (d-b)).mono fun x hx => by linarith
    have h₂ : Tendsto (fun x : ℝ => d-x) atTop atBot :=
      tendsto_atBot.2 fun b => (eventually_ge_atTop (d-b)).mono fun x hx => by linarith
    exact (h₁.mono_right le_sup_right).sup (h₂.mono_right le_sup_left)
  intro n
  have hb := (((Mod.const d).sub Mod.id).pow n _ hg).vanish.comp hd
  exact hb.congr fun x => by simp only [Function.comp_apply,sub_sub_cancel,mul_comm]

theorem flat_exp (c : ℝ) : Flat (fun x => phi x * exp (x*c)) := by
  convert (flat_phi.affine c).scale (exp (c^2/2)) using 1
  ext x
  rw [shifted]
  unfold ker
  rw [mul_left_comm,←exp_add]
  rw [show c^2/2+(x*c-c^2/2)=x*c by ring]

theorem Law.flat (M : Law) : Flat (fun x => phi x * M.rem x ^ 2) := by
  have hm : Mod (fun x => (1+M.ν*f M.t M.v x)^2) :=
    ((Mod.const 1).add ((Mod.const M.ν).mul (mod_f M.t M.v))).pow 2
  apply ((((flat_exp 2).add (flat_exp (-2))).add (hm _ flat_phi)).scale 2).mono
  intro x
  have hu : M.amp x ≤ exp |x| := by
    apply le_trans (b:=∫ _ : ℝ, exp |x| ∂M.μ)
    · apply integral_mono_ae (M.int (by unfold ker; fun_prop)) (integrable_const _)
      filter_upwards [M.support] with z hz
      apply exp_le_exp.mpr
      have h₁ := (le_abs_self (x*z)).trans (le_of_eq (abs_mul x z))
      nlinarith [abs_nonneg x,mul_le_mul_of_nonneg_left hz (abs_nonneg x)]
    simp
  have h₂ : M.amp x ^ 2 ≤ exp (x*2)+exp (x*(-2)) := by
    have hv := pow_le_pow_left₀ (show 0 ≤ M.amp x by linarith [M.lower x]) hu 2
    rw [←exp_nat_mul] at hv
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,show (2:ℕ)*x=x*2 by norm_num;ring] at hv
      exact hv.trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [abs_of_nonpos h,show (2:ℕ)*(-x)=x*(-2) by norm_num;ring] at hv
    exact hv.trans (le_add_of_nonneg_left (exp_pos _).le)
  have hh : M.rem x ^ 2 ≤ 2*(exp (x*2)+exp (x*(-2))+(1+M.ν*f M.t M.v x)^2) := by
    rw [M.amp_split] at h₂
    linarith only [h₂,sq_nonneg (2*(1+M.ν*f M.t M.v x)+M.rem x)]
  rw [abs_of_nonneg (mul_nonneg (phi_pos x).le (sq_nonneg _))]
  linarith only [mul_le_mul_of_nonneg_left hh (phi_pos x).le]

end AppendixE.Fit
