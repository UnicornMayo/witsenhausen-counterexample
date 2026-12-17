import EFitHeatJet
import ESeriesBase

/-! The Hermite integrals used for the certified heat equation agree
with the signed derivatives of the Gaussian convolution. -/
noncomputable section
namespace AppendixE.Fit.Heat
open Real MeasureTheory AppendixA End.Heat
set_option maxHeartbeats 4400000
set_option maxRecDepth 9000

theorem int_five (d L a b c e f g : ℝ) :
    (∫ y, (a+b*y+c*y^2+e*y^3+f*y^4+g*y^5)*w d L y) =
      a*m d 0 L+b*m d 1 L+c*m d 2 L+e*m d 3 L+f*m d 4 L+g*m d 5 L := by
  let v := fun i : ℕ => fun y => y^i*w d L y
  have hv (k : ℝ) (i : ℕ) : Integrable (fun t : ℝ => k*v i t) volume :=
    (int_m d L i).const_mul k
  have he (t : ℝ) : (a+b*t+c*t^2+e*t^3+f*t^4+g*t^5)*w d L t =
      a*v 0 t+b*v 1 t+c*v 2 t+e*v 3 t+f*v 4 t+g*v 5 t := by
    unfold v;ring
  have h₁ : Integrable (fun t => a*v 0 t+b*v 1 t) volume := (hv a 0).add (hv b 1)
  have h₂ : Integrable (fun t => a*v 0 t+b*v 1 t+c*v 2 t) volume := h₁.add (hv c 2)
  have h₃ : Integrable (fun t => a*v 0 t+b*v 1 t+c*v 2 t+e*v 3 t) volume := h₂.add (hv e 3)
  have h₄ : Integrable (fun t => a*v 0 t+b*v 1 t+c*v 2 t+e*v 3 t+f*v 4 t) volume := h₃.add (hv f 4)
  simp_rw [he]
  rw [integral_add h₄ (hv g _),integral_add h₃ (hv f _),integral_add h₂ (hv e _),
    integral_add h₁ (hv c _),integral_add (hv a _) (hv b _)]
  simp_rw [integral_const_mul]
  rfl

theorem translate_herm (d L a : ℝ) {i : ℕ} (hi : i ≤ 5) :
    (∫ y, Series.H i (y+a)*w d L y) = mix (fun j => herm d j L) a i := by
  interval_cases i
  · convert int_five d L 1 0 0 0 0 0 using 1
    · congr 1;ext y;norm_num [Series.H]
    norm_num [herm,mix]
  · convert int_five d L a 1 0 0 0 0 using 1
    · congr 1;ext y;congr 1;norm_num [Series.H];ring
    norm_num [herm,mix];ring
  · convert int_five d L (a^2-1) (2*a) 1 0 0 0 using 1
    · congr 1;ext y;congr 1;norm_num [Series.H];ring
    norm_num [herm,mix];ring
  · convert int_five d L (a^3-3*a) (3*a^2-3) (3*a) 1 0 0 using 1
    · congr 1;ext y;congr 1;norm_num [Series.H];ring
    norm_num [herm,mix];ring
  · convert int_five d L (a^4-6*a^2+3) (4*a^3-12*a) (6*a^2-6) (4*a) 1 0 using 1
    · congr 1;ext y;congr 1;norm_num [Series.H];ring
    norm_num [herm,mix];ring
  convert int_five d L (a^5-10*a^3+15*a) (5*a^4-30*a^2+15) (10*a^3-30*a)
    (10*a^2-10) (5*a) 1 using 1
  · congr 1;ext y;congr 1;norm_num [Series.H];ring
  norm_num [herm,mix];ring

theorem kernel_eq (t : ℝ) : Space.K t = Mixture.K t := by
  rw [Mixture.K,←one_div,eq_div_iff (mul_pos (by norm_num) (cosh_pos _)).ne',mul_comm]
  exact Space.K_cos _

theorem shifted (d L : ℝ) {i : ℕ} (hi : i ≤ 5) :
    mix (fun j => herm d j L) (-(d/2)) i =
      U d L * (∫ y, phi y * Series.H i y * Space.K (d*y-L)) := by
  rw [←translate_herm _ _ _ hi,←integral_const_mul,
    ←integral_add_right_eq_self (fun y => Series.H i (y+ -(d/2))*w d L y) (d/2)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [translated,kernel_eq,show y+d/2+ -(d/2)=y by ring]
  ring

theorem heat_eq {d : ℝ} (hd : 0 < d) (L : ℝ) {i : ℕ} (hi : i ≤ 5) :
    Series.heat d L i = heat d i L := by
  have hu := U_pos d L
  rw [Series.heat,div_eq_iff (by positivity)]
  apply mul_left_cancel₀ hu.ne'
  rw [←shifted _ _ hi]
  interval_cases i <;> norm_num [heat,mix,Q] <;> field_simp <;> ring

theorem series_deriv {d : ℝ} (hd : 0 < d) (L : ℝ) {i : ℕ} (hi : i ≤ 4) :
    HasDerivAt (fun t => Series.heat d t i) (-Series.heat d L (i+1)) L := by
  rw [heat_eq hd L (show i+1 ≤ 5 by omega)]
  simp_rw [fun t => heat_eq hd t (show i ≤ 5 by omega)]
  exact heat_d hd L i hi

#print axioms heat_eq
#print axioms series_deriv
end AppendixE.Fit.Heat
