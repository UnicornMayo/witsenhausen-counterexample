import EFitWeight
import EFitCrossBound

/-! Direct upper primitives for both diagonal terms and for the mixed term.
In particular, the estimate is one-sided on the mixed term and uniform
over the mass ratio. -/
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Topology Real AppendixA
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Pair
variable (P : Pair)
theorem rlim : Tendsto P.r atBot (𝓝 0) ∧ Tendsto P.r atTop (𝓝 1) := by
  have hr (P : Pair) : Tendsto P.r atBot (𝓝 0) := by
    have hl := P.pd
    have h : Tendsto (fun y => P.d*(y-P.d/2)/2) atBot atBot := by
      refine tendsto_atBot.2 fun c => ?_
      filter_upwards [eventually_le_atBot (2*c/P.d+P.d/2)] with y hy
      have hh := (le_div_iff₀ hl).mp (show y-P.d/2 ≤ 2*c/P.d by linarith)
      linarith
    have h₁ : Tendsto P.root atBot (𝓝 0) := by
      simpa only [mul_zero] using! (tendsto_exp_atBot.comp h).const_mul (√P.n/√P.m)
    have h₂ := (h₁.pow 2).div ((h₁.pow 2).const_add 1) (by norm_num)
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero,zero_div] at h₂
    exact h₂.congr fun x => (P.r_root x).symm
  have ht : Tendsto (fun x => P.d-x) atTop atBot :=
    tendsto_atBot.2 (fun c => (eventually_ge_atTop (P.d-c)).mono fun y hy => by linarith)
  have ht' := ((hr P.rev).comp ht).const_sub 1
  rw [sub_zero] at ht'
  exact ⟨hr P,ht'.congr fun x => P.rev_s x⟩

theorem bound_aR : Bound P.aR 1 :=
  ⟨P.r,_,_,P.rlim.1,P.rlim.2,by norm_num,fun x => ⟨_,P.dr x,le_rfl⟩⟩

private theorem diag_alg (p r d x y yp q w e V : ℝ) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : p*((d-x)*y^2/2-y*yp-q+e*w) ≤ V-e) :
    p*(1-r)*(yp-d*r*y)^2 ≤ e*p+(V-e)*(d*r*(1-r))+
      (-x*p*(-q-r*(e*w-q)-d*r*(1-r)*y^2/2)+p*
        (-(x*q-yp^2+e)-
          ((d*r*(1-r))*(e*w-q)+r*(e*(x*w+1-(x-1)^16/46206736)-(x*q-yp^2+e)))-
           (((d*(d*r*(1-r))*(1-r)+d*r*(-(d*r*(1-r))))*y^2+d*r*(1-r)*(2*y*yp))/2))) := by
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ d*r*(1-r) by
    have := sub_nonneg.mpr hu; positivity),
    show 0 ≤ p*r*e*(x-1)^16/46206736 by positivity]

theorem one {t v : ℝ} (ht : Vert t v) :
    Bound (fun x => phi x * P.s x * (fp t v x-P.d*P.r x*f t v x)^2) (diag P.d) := by
  have he : 0 ≤ e t v := by unfold e; positivity
  have hv : e t v ≤ 1.119 := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [e,a]
  have h₀ : 0 ≤ diag P.d - e t v := by
    have hmin : 5.8 ≤ min P.d 7.34 := le_min P.lo (by norm_num)
    unfold diag dv h
    linarith [show 0 ≤ max 0 (P.d-7.34) by positivity]
  have h₁ := (phi_bound.scale he).add (P.bound_aR.scale h₀)
  rw [show e t v*1+(diag P.d-e t v)*1 = diag P.d by ring] at h₁
  let Z (x : ℝ) := -Q t v x - P.r x*(e t v * W x-Q t v x) -
    P.d*P.r x*P.s x*f t v x^2/2
  have hm : Mod Z := by
    unfold Z
    simp_rw [← zero_sub (Q t v _)]
    exact (((Mod.const 0).sub (mod_Q t v)).sub
      (P.mr.mul (((Mod.const _).mul mod_W).sub (mod_Q t v)))).sub
      (((((Mod.const _).mul P.mr).mul P.ms).mul ((mod_f t v).pow 2)).div 2)
  apply h₁.shift (hm _ flat_phi).vanish
  intro x
  have hz := (((dQ t v x).neg.sub ((P.dr x).mul
    (((dW x).const_mul (e t v)).sub (dQ t v x)))).sub
    (((((P.dr x).const_mul P.d).mul (P.ds x)).mul ((df t v x).pow 2)).div_const 2))
  refine ⟨_,(Free.dphi x).mul hz,?_⟩
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,
    show (2:ℕ)-1 = 1 by decide,pow_one,aR,s]
  exact diag_alg _ _ _ _ _ _ _ _ _ _ (phi_pos x).le (P.rpos x).le (P.rle x) P.pd.le he
    (diag_cap ht P.lo x)

theorem one_left {t v : ℝ} (ht : Vert t v) :
    Bound (fun x => P.p x * (P.left (f t v) (fp t v) x)^2) (P.m * diag P.d) := by
  apply ((P.one ht).scale P.pm.le).mono _ le_rfl
  intro x
  unfold left
  rw [mul_pow,sq (P.s x),←mul_assoc,←mul_assoc,P.ps]
  exact le_of_eq (by ring)

theorem one_right {t v : ℝ} (ht : Vert t v) :
    Bound (fun x => P.p x * (P.right (f t v) (fp t v) x)^2) (P.n * diag P.d) := by
  apply ((P.rev.one_left ht).reverse P.d).mono _ le_rfl
  intro x
  unfold left right
  rw [P.rev_p,P.rev_s,P.rev_r]
  change _ ≤ P.p x * (P.r x*(fp t v (P.d-x)-P.d*P.s x*f t v (P.d-x)))^2
  exact le_of_eq (by ring)

theorem radial {t v u w : ℝ} (ht : Vert t v) (hu : Vert u w) :
    Bound (fun x => P.m*phi x*P.r x * C t v u w P.d x / 2) (√P.m*√P.n * cross P.d) := by
  let b := √P.m*√P.n * rate P.d / P.d
  refine ⟨fun x => b*arctan (P.root x),_,_,P.rootlim.1.const_mul b,P.rootlim.2.const_mul b,?_,
    fun x => ⟨_,(P.droot' x).const_mul b,?_⟩⟩
  · have hp := mul_le_mul_of_nonneg_left (rate_cap P.lo)
      (show 0 ≤ √P.m*√P.n by positivity)
    unfold b
    exact le_trans (le_of_eq (by ring)) hp
  have h₀ := mul_le_mul_of_nonneg_left (cross_cap ht hu P.lo x)
    (mul_nonneg (mul_pos P.pm (phi_pos x)).le (P.rpos x).le)
  apply le_trans (div_le_div_of_nonneg_right h₀ (by norm_num : 0 ≤ (2:ℝ)))
  rw [P.r_root,show ∀ a r : ℝ, a*(r^2/(1+r^2))=a*r*(r/(1+r^2)) by intros;ring,P.odds]
  unfold b rate phi
  rw [show -((P.d / 2)^2)/2 = -(P.d^2)/8 by ring,
      exp_add (P.d-5.8) ((x-P.d/2)^2/2),exp_sub (P.d-5.8) (P.d^2/8),
      neg_div,exp_neg,neg_div,exp_neg]
  have hd := P.pd
  apply le_of_eq
  field_simp

private theorem cross_alg (m p r d x y z yp zp ypp zpp B : ℝ)
    (h : p*(1-r) = m)
    (h' : B = y*(d*zp-zpp-(1+(d-x)*(d-(d-x)))*z/2)+z*(d*yp-ypp-(1+x*(d-x))*y/2)) :
    p*((1-r)*(yp-d*r*y))*(r*(d*(1-r)*z-zp)) =
    m*r*B/2 + m*r*((d*(1-r)-x)*(yp*z-y*zp+(x-d*r)*y*z)/2 +
       (ypp*z-yp*zp-(yp*zp-y*zpp)+(1-d*(d*r*(1-r)))*y*z+(x-d*r)*yp*z-(x-d*r)*y*zp)/2) := by
  rw [← h,h']; ring

theorem mixed {t v u w : ℝ} (ht : Vert t v) (hu : Vert u w) :
    Bound (fun x => P.p x * P.left (f t v) (fp t v) x * P.right (f u w) (fp u w) x)
      (√P.m*√P.n * cross P.d) := by
  let m (x : ℝ) := P.m*phi x*P.r x
  let z (x : ℝ) := f u w (P.d-x)
  let zp (x : ℝ) := fp u w (P.d-x)
  let zpp (x : ℝ) := fpp u w (P.d-x)
  let Z (x : ℝ) := (fp t v x * z x - f t v x * zp x +
       (x-P.d*P.r x)*f t v x*z x)/2
  have hZ : Mod Z := by
    exact ((((mod_fp t v).mul (mod_flip P.d u w)).sub
      ((mod_f t v).mul (mod_flip' P.d u w))).add
      (((Mod.id.sub ((Mod.const P.d).mul P.mr)).mul (mod_f t v)).mul (mod_flip P.d u w))).div 2
  have hm : Flat m := by
    unfold m; simp_rw [mul_comm P.m]; exact P.mr _ (Mod.const _ _ flat_phi)
  apply (P.radial ht hu).shift (hZ _ hm).vanish
  intro x
  have h₁ : HasDerivAt m (m x*(P.d*P.s x-x)) x :=
    (((Free.dphi x).const_mul P.m).mul (P.dr x)).congr_deriv (by unfold m aR;ring)
  have h₂ : HasDerivAt z (-zp x) x :=
    ((df u w (P.d-x)).comp x ((hasDerivAt_id' x).const_sub P.d)).congr_deriv (by unfold zp; ring)
  have h₃ : HasDerivAt zp (-zpp x) x :=
    ((dfp u w (P.d-x)).comp x ((hasDerivAt_id' x).const_sub P.d)).congr_deriv
      (by unfold zpp; ring)
  have h₄ := ((((dfp t v x).mul h₂).sub ((df t v x).mul h₃)).add
    ((((hasDerivAt_id' x).sub ((P.dr x).const_mul P.d)).mul (df t v x)).mul h₂)).div_const 2
  refine ⟨_,h₁.mul h₄,?_⟩
  have hh := cross_alg _ _ _ P.d x (f t v x) (z x) (fp t v x) (zp x) (fpp t v x)
    (zpp x) (C t v u w P.d x) (show P.p x * (1-P.r x) = P.m*phi x from P.ps x) rfl
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,left,right,aR,m,s,z,zp,zpp] at *
  exact le_of_eq (hh.trans (by ring))

#print axioms one_left
#print axioms mixed
end Pair
end AppendixE.Fit
