import EEndGlobal

/-! A recurrence for tilted Gaussian moments on the unit interval.
Tilting by a further centered Gaussian can only lower the weighted mean. -/
noncomputable section
namespace AppendixE.End.Tilt
open MeasureTheory Real Set
set_option maxHeartbeats 2000000

def W (q t : ℝ) (j : ℕ) (x : ℝ) := (1-x^2)^j*exp (t*x-q*x^2/2)
def I (q t : ℝ) (j : ℕ) := ∫ x in (-1:ℝ)..1, W q t j x
def L (q t : ℝ) (j : ℕ) := ∫ x in (-1:ℝ)..1, x*W q t j x
def J (q t : ℝ) (j : ℕ) := ∫ x in (-1:ℝ)..1, x^2*W q t j x
def A (q t : ℝ) (j : ℕ) := L q t j / I q t j
def n (j : ℕ) : ℝ := 2*((j:ℝ)+1)

theorem cont (q t : ℝ) (j : ℕ) : Continuous (W q t j) := by unfold W;fun_prop

theorem pos {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (q t : ℝ) (j : ℕ) :
    0 ≤ W q t j x := by
  have hs : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  unfold W;positivity

theorem mass (q t : ℝ) (j : ℕ) : 0 < I q t j := by
  apply intervalIntegral.integral_pos (by norm_num) (cont q t j).continuousOn
    (fun _ hx => pos (Ioc_subset_Icc_self hx) q t j)
  exact ⟨0,by norm_num,by simp [W]⟩

theorem variance (q t : ℝ) (j : ℕ) : 0 ≤ J q t j :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ hx => mul_nonneg (sq_nonneg _) (pos hx _ _ _))

theorem coeff (q t : ℝ) (j : ℕ) : L q t j = A q t j*I q t j := by
  rw [A,div_mul_cancel₀ _ (mass _ _ _).ne']

def X (q t : ℝ) (j : ℕ) (x : ℝ) :=
  t*W q t (j+1) x - q*(x*W q t (j+1) x) - n j*(x*W q t j x)

def Y (q t : ℝ) (j : ℕ) (x : ℝ) :=
  ((n j+1)*W q t (j+1) x + t*(x*W q t (j+1) x)) -
    q*(x^2*W q t (j+1) x) - n j*W q t j x

theorem dX (q t x : ℝ) (j : ℕ) : HasDerivAt (W q t (j+1)) (X q t j x) x := by
  have h := hasDerivAt_id' x
  have h₁ := (((h.pow 2).const_sub 1).pow (j+1))
  have h₂ := ((h.const_mul t).sub (((h.pow 2).const_mul q).div_const 2)).exp
  refine (h₁.mul h₂).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.sub_apply,X,W,n,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem dY (q t x : ℝ) (j : ℕ) :
    HasDerivAt (fun y => y*W q t (j+1) y) (Y q t j x) x := by
  refine ((hasDerivAt_id' x).mul (dX q t x j)).congr_deriv ?_
  simp only [Y,X,W,pow_succ]
  ring

theorem recurrence (q t : ℝ) (j : ℕ) :
    n j * L q t j = t*I q t (j+1)-q*L q t (j+1) ∧
    n j * I q t j = (n j+1)*I q t (j+1)+t*L q t (j+1)-q*J q t (j+1) := by
  have iw (k : ℕ) : IntervalIntegrable (W q t k) volume (-1) 1 :=
    (cont q t k).intervalIntegrable _ _
  have il (k : ℕ) : IntervalIntegrable (fun x => x*W q t k x) volume (-1) 1 :=
    (continuous_id'.mul (cont q t k)).intervalIntegrable _ _
  have ij (k : ℕ) : IntervalIntegrable (fun x => x^2*W q t k x) volume (-1) 1 :=
    ((continuous_id'.pow 2).mul (cont q t k)).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun x => t*W q t (j+1) x-q*(x*W q t (j+1) x)) volume (-1) 1 :=
    ((iw _).const_mul _).sub ((il _).const_mul _)
  have hm : IntervalIntegrable (fun x => (n j+1)*W q t (j+1) x+t*(x*W q t (j+1) x)) volume (-1) 1 :=
    ((iw _).const_mul _).add ((il _).const_mul _)
  have hs : IntervalIntegrable (fun x => (n j+1)*W q t (j+1) x+t*(x*W q t (j+1) x)-
      q*(x^2*W q t (j+1) x)) volume (-1) 1 := hm.sub ((ij _).const_mul _)
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=-1) (b:=1)
    (fun x _ => dX q t x j) ((show Continuous (X q t j) by unfold X W;fun_prop).intervalIntegrable _ _)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=-1) (b:=1)
    (fun x _ => dY q t x j) ((show Continuous (Y q t j) by unfold Y W;fun_prop).intervalIntegrable _ _)
  have hn : W q t (j+1) (-1) = 0 := by simp [W]
  have hp : W q t (j+1) 1 = 0 := by simp [W]
  unfold X at h₁
  unfold Y at h₂
  rw [intervalIntegral.integral_sub hk ((il _).const_mul _),
    intervalIntegral.integral_sub ((iw _).const_mul _) ((il _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hn,hp] at h₁
  rw [intervalIntegral.integral_sub hs ((iw _).const_mul _),
    intervalIntegral.integral_sub hm ((ij _).const_mul _),
    intervalIntegral.integral_add ((iw _).const_mul _) ((il _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hn,hp] at h₂
  unfold L I J
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem zero (t : ℝ) (j : ℕ) :
    A 0 t j*(n j+1+t*A 0 t (j+1)) = t := by
  obtain ⟨ha,hb⟩ := recurrence 0 t j
  rw [coeff] at ha
  rw [coeff] at hb
  apply mul_right_cancel₀ (mass 0 t (j+1)).ne'
  linarith only [ha,congrArg (fun x => A 0 t j*x) hb]

theorem zero_nonnegative {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ A 0 t j := by
  have hn : 0 < n j := by unfold n;positivity
  apply div_nonneg _ (mass _ _ _).le
  apply nonneg_of_mul_nonneg_right _ hn
  rw [(recurrence _ _ _).1,zero_mul,sub_zero]
  exact mul_nonneg ht (mass _ _ _).le

#print axioms zero
end AppendixE.End.Tilt

namespace AppendixE.End.Tilt
open MeasureTheory Real Set
set_option maxHeartbeats 2200000

def response (t x : ℝ) := x*(1-2/(1+exp (2*t*x)))
def centered (q t m : ℝ) (j : ℕ) (x : ℝ) := (x-m)*W q t j x
def mirror (q t m : ℝ) (j : ℕ) (x : ℝ) := centered q t m j x+centered q t m j (-x)

theorem response_cont (t : ℝ) : Continuous (response t) := by
  unfold response
  exact continuous_id'.mul (continuous_const.sub
    (continuous_const.div (continuous_const.add (by fun_prop)) (by intro x;positivity)))

theorem increasing {t : ℝ} (ht : 0 ≤ t) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    response t x ≤ response t y := by
  have hh := one_le_exp_iff.mpr (show 0 ≤ 2*t*x by positivity)
  have h₁ : 0 ≤ 1-2/(1+exp (2*t*x)) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*t))
  exact mul_le_mul hy (sub_le_sub_left
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add le_rfl h₂)) _)
    h₁ (hx.trans hy)

theorem paired (q t m x : ℝ) (j : ℕ) :
    mirror q t m j x =
      exp (-q*x^2/2)*((response t x-m)*(W 0 t j x+W 0 t j (-x))) := by
  have hh : exp (2*t*x) = exp (t*x)^2 := by rw [show 2*t*x=t*x+t*x by ring,exp_add,sq]
  unfold mirror centered W response
  rw [neg_sq,mul_neg,zero_mul,zero_div,sub_zero,sub_zero,hh]
  rw [show t*x-q*x^2/2=t*x+(-q*x^2/2) by ring,
    show -(t*x)-q*x^2/2= -(t*x)+(-q*x^2/2) by ring,exp_add,exp_add,exp_neg]
  field_simp
  ring

theorem cent_cont (q t m : ℝ) (j : ℕ) : Continuous (centered q t m j) := by
  unfold centered W;fun_prop

theorem mir_cont (q t m : ℝ) (j : ℕ) : Continuous (mirror q t m j) :=
  (cent_cont _ _ _ _).add ((cent_cont _ _ _ _).comp continuous_id'.neg)

theorem mir_int (q t m : ℝ) (j : ℕ) :
    (∫ x in (0:ℝ)..1, mirror q t m j x) = L q t j-m*I q t j := by
  have h₁ : IntervalIntegrable (fun x => centered q t m j (-x)) volume 0 1 :=
    ((cent_cont _ _ _ _).comp continuous_id'.neg).intervalIntegrable _ _
  unfold mirror
  rw [intervalIntegral.integral_add ((cent_cont _ _ _ _).intervalIntegrable _ _) h₁,
    intervalIntegral.integral_comp_neg,neg_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals ((cent_cont _ _ _ _).intervalIntegrable _ _)
      ((cent_cont _ _ _ _).intervalIntegrable _ _)]
  unfold centered
  simp_rw [sub_mul]
  have h₂ : IntervalIntegrable (fun x => x*W q t j x) volume (-1) 1 :=
    (continuous_id'.mul (cont _ _ _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₂ ((cont _ _ _).intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul]
  rfl

theorem compare {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (j : ℕ) :
    A q t j ≤ A 0 t j := by
  let m := A 0 t j
  have hm : 0 ≤ m := zero_nonnegative ht j
  obtain ⟨c,hc,hl,hr⟩ : ∃ c ∈ Icc (0:ℝ) 1, response t c ≤ m ∧
      (c = 1 ∨ m ≤ response t c) := by
    rcases le_total (response t 1) m with h|h
    · exact ⟨1,by norm_num,h,Or.inl rfl⟩
    have h₀ : response t 0 ≤ m := by simpa only [response,zero_mul] using!
      (show (0:ℝ)*(1-2/(1+exp (2*t*0))) ≤ m by rw [zero_mul];exact hm)
    obtain ⟨c,hc,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
      (response_cont t).continuousOn (show m ∈ Icc (response t 0) (response t 1) from ⟨h₀,h⟩)
    exact ⟨c,hc,he.le,Or.inr he.ge⟩
  let r (y : ℝ) := exp (-q*y^2/2)
  have hmon (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) : r y ≤ r x :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 2) hq])
  have hcomp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      mirror q t m j x ≤ r c*mirror 0 t m j x := by
    rw [paired,paired,neg_zero,zero_mul,zero_div,exp_zero,one_mul]
    have hp : 0 ≤ W 0 t j x+W 0 t j (-x) :=
      add_nonneg (pos ⟨by linarith [hx.1],hx.2⟩ _ _ _)
        (pos ⟨by linarith [hx.2],by linarith [hx.1]⟩ _ _ _)
    rcases le_or_gt x c with h|h
    · exact mul_le_mul_of_nonpos_right (hmon _ _ hx.1 h)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((increasing ht hx.1 h).trans hl)) hp)
    have hb := hr.resolve_left (by linarith [hx.2])
    exact mul_le_mul_of_nonneg_right (hmon _ _ hc.1 h.le)
      (mul_nonneg (sub_nonneg.mpr (hb.trans (increasing ht hc.1 h.le))) hp)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 1)
    ((mir_cont _ _ _ _).intervalIntegrable _ _)
    ((mir_cont _ _ _ _).intervalIntegrable _ _ |>.const_mul (r c)) hcomp
  rw [mir_int,intervalIntegral.integral_const_mul,mir_int,coeff 0 t j,
    show A 0 t j = m by rfl,sub_self,mul_zero] at hh
  exact (div_le_iff₀ (mass q t j)).mpr (sub_nonpos.mp hh)

#print axioms compare
end AppendixE.End.Tilt
