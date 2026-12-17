import EStateLaw
import AElement

/-! A tensor Bernstein certificate for the complete continuum of
admissible tilts. No chord comparison or case split on the tilt. -/
noncomputable section
namespace AppendixE.Tilt
open Set
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

def M : ℝ := 4.81^2/3
def check (l r d v : ℝ) :=
  let s := (r-l)/2
  let h := (r+l)/2
  let c := s+d
  let T := (h*v)^2
  (M-c^2-h^2)*(15+16*T/13)+2*h^2*(1+c*v)*(5+T/13)

def level (a b c d e f x : ℝ) := a*(1-x)^5+b*x*(1-x)^4+c*x^2*(1-x)^3+
  d*x^3*(1-x)^2+e*x^4*(1-x)+f*x^5

theorem level_pos {a b c d e f x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ level a b c d e f x := by
  have h := hx.1
  have ht := sub_nonneg.mpr hx.2
  unfold level
  positivity

private theorem cell00 {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ check 1.9 1.9 (2.91*x) (2.91*x*(10/41+21/82*y)) := by
  let f0 := level (195261/2000) (195261/400) (255143423585559/273162500000) (232050441631677/273162500000) (154320623678700681/447986500000000) (17244530130067161/447986500000000) x
  have h0 : 0 ≤ f0 := by apply level_pos hx <;> norm_num
  let f1 := level (585783/2000) (585783/400) (3963309486737067/1365812500000) (3889231023336201/1365812500000) (283928944596404643/218530000000000) (39759180760543203/218530000000000) x
  have h1 : 0 ≤ f1 := by apply level_pos hx <;> norm_num
  let f2 := level (585783/2000) (585783/400) (8028904710645279/2665000000000) (8475597181935837/2665000000000) (168941586420657243/106600000000000) (26184951969034923/106600000000000) x
  have h2 : 0 ≤ f2 := by apply level_pos hx <;> norm_num
  let f3 := level (195261/2000) (195261/400) (67922488775559/65000000000) (76847816326677/65000000000) (32886942710953281/52000000000000) (418425897696837/4000000000000) x
  have h3 : 0 ≤ f3 := by apply level_pos hx <;> norm_num
  have he : check 1.9 1.9 (2.91*x) (2.91*x*(10/41+21/82*y)) =
      f0*(1-y)^3 + f1*y*(1-y)^2 + f2*y^2*(1-y) + f3*y^3 := by
    unfold f0 f1 f2 f3 level check M
    ring
  rw [he]
  have hh := hy.1
  have ht := sub_nonneg.mpr hy.2
  positivity

private theorem cell01 {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ check 1.9 4.81 (2.91*x) (2.91*x*(10/41+21/82*y)) := by
  let f0 := level (5529/200) (41801606121/328000000) (540376040270239929/1748240000000000) (55926081005235817960641/143355680000000000000) (6654742905342718116141/35838920000000000000) (696983720650468681923/143355680000000000000) x
  have h0 : 0 ≤ f0 := by apply level_pos hx <;> norm_num
  let f1 := level (16587/200) (3308760387801/6560000000) (27923967509131646379/17482400000000000) (164739946951594537771923/69929600000000000000) (23531319816436822792923/17482400000000000000) (893032922516975301213/5379200000000000000) x
  have h1 : 0 ≤ f1 := by apply level_pos hx <;> norm_num
  let f2 := level (16587/200) (2054712204171/3280000000) (38111648616348654249/17056000000000000) (116370440758687941661923/34112000000000000000) (16846599811050141237423/8528000000000000000) (8699327514831531785769/34112000000000000000) x
  have h2 : 0 ≤ f2 := by apply level_pos hx <;> norm_num
  let f3 := level (5529/200) (39919418121/160000000) (393675972048259929/416000000000000) (24252550843609221850641/16640000000000000000) (3586269848816036560641/4160000000000000000) (2147960749001321551923/16640000000000000000) x
  have h3 : 0 ≤ f3 := by apply level_pos hx <;> norm_num
  have he : check 1.9 4.81 (2.91*x) (2.91*x*(10/41+21/82*y)) =
      f0*(1-y)^3 + f1*y*(1-y)^2 + f2*y^2*(1-y) + f3*y^3 := by
    unfold f0 f1 f2 f3 level check M
    ring
  rw [he]
  have hh := hy.1
  have ht := sub_nonneg.mpr hy.2
  positivity

private theorem cell10 {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ check 4.81 1.9 (2.91*x) (2.91*x*(10/41+21/82*y)) := by
  let f0 := level (5529/200) (48873993879/328000000) (691159347270799929/1748240000000000) (88508913385859987107359/143355680000000000000) (62904478456404663/134480000000000) (17824527133717237828641/143355680000000000000) x
  have h0 : 0 ≤ f0 := by apply level_pos hx <;> norm_num
  let f1 := level (16587/200) (2131775612199/6560000000) (15377309801214326379/17482400000000000) (122890925732557135324077/69929600000000000000) (2130778817134827813/1344800000000000) (32493695313269876467923/69929600000000000000) x
  have h1 : 0 ≤ f1 := by apply level_pos hx <;> norm_num
  let f2 := level (16587/200) (665555795829/3280000000) (9217195322835054249/17056000000000000) (54439474076414309326077/34112000000000000000) (2273164578988757703/1312000000000000) (19004494066341899449923/34112000000000000000) x
  have h2 : 0 ≤ f2 := by apply level_pos hx <;> norm_num
  let f3 := level (5529/200) (4312581879/160000000) (23364875131459929/416000000000000) (7391838817957161109359/16640000000000000000) (19708736725584663/32000000000000) (3802803569189260810641/16640000000000000000) x
  have h3 : 0 ≤ f3 := by apply level_pos hx <;> norm_num
  have he : check 4.81 1.9 (2.91*x) (2.91*x*(10/41+21/82*y)) =
      f0*(1-y)^3 + f1*y*(1-y)^2 + f2*y^2*(1-y) + f3*y^3 := by
    unfold f0 f1 f2 f3 level check M
    ring
  rw [he]
  have hh := hy.1
  have ht := sub_nonneg.mpr hy.2
  positivity

private theorem cell11 {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ check 4.81 4.81 (2.91*x) (2.91*x*(10/41+21/82*y)) := by
  let f0 := level 0 0 (1437787483820133/8405000000000) (4313362451460399/8405000000000) (164514790872723926637/344605000000000000) (46616217199473020637/344605000000000000) x
  have h0 : 0 ≤ f0 := by apply level_pos hx <;> norm_num
  let f1 := level 0 0 (53575568022074283/84050000000000) (160726704066222849/84050000000000) (305894360015715256911/168100000000000000) (91592087927418124911/168100000000000000) x
  have h1 : 0 ≤ f1 := by apply level_pos hx <;> norm_num
  let f2 := level 0 0 (46204372710325773/82000000000000) (138613118130977319/82000000000000) (144494230808973733911/82000000000000000) (52085485388322187911/82000000000000000) x
  have h2 : 0 ≤ f2 := by apply level_pos hx <;> norm_num
  let f3 := level 0 0 (194212703015133/2000000000000) (582638109045399/2000000000000) (20759853338482403637/40000000000000000) (12991345217877083637/40000000000000000) x
  have h3 : 0 ≤ f3 := by apply level_pos hx <;> norm_num
  have he : check 4.81 4.81 (2.91*x) (2.91*x*(10/41+21/82*y)) =
      f0*(1-y)^3 + f1*y*(1-y)^2 + f2*y^2*(1-y) + f3*y^3 := by
    unfold f0 f1 f2 f3 level check M
    ring
  rw [he]
  have hh := hy.1
  have ht := sub_nonneg.mpr hy.2
  positivity

def Endpoint (t : ℝ) := t = 1.9 ∨ t = 4.81

theorem poly {d v l r : ℝ} (hl : Endpoint l) (hr : Endpoint r) (hd : d ∈ Icc (0:ℝ) 2.91)
    (hv : v ∈ Icc (d/4.1) (d/2)) : 0 ≤ check l r d v := by
  obtain ⟨x,hx,hxd⟩ : ∃ x ∈ Icc (0:ℝ) 1, d = 2.91*x :=
    ⟨d/2.91,⟨div_nonneg hd.1 (by norm_num),(div_le_iff₀ (by norm_num : (0:ℝ)<2.91)).mpr (by linarith [hd.2])⟩,by ring⟩
  have hv₁ := (div_le_iff₀ (by norm_num : (0:ℝ)<4.1)).mp hv.1
  obtain ⟨y,hy,hyv⟩ : ∃ y ∈ Icc (0:ℝ) 1, v = d*(10/41+21/82*y) := by
    rcases hd.1.eq_or_lt with h|h
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [hv.1,hv.2]⟩
    refine ⟨(82*v-20*d)/(21*d),⟨div_nonneg (by linarith [hv.1]) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith [hv.2])⟩,?_⟩
    field_simp
    ring
  rw [hyv,hxd]
  rcases hl with rfl|rfl <;> rcases hr with rfl|rfl
  · exact cell00 hx hy
  · exact cell01 hx hy
  · exact cell10 hx hy
  · exact cell11 hx hy

#print axioms poly
end AppendixE.Tilt

/-! A four-step integration by parts bounds all exponentially tilted
second moments on a bounded interval. We integrate in the original
coordinate, without any appeal to special functions. -/
noncomputable section
namespace AppendixE.Tilt
open Set Real MeasureTheory
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def xi (s h t : ℝ) := (s-t)/h
def F (s h v : ℝ) (j : ℕ) (t : ℝ) := (1-(xi s h t)^2)^j * exp (-v*t)
def A (s h v : ℝ) (j : ℕ) := ∫ t in (s-h)..(s+h), F s h v j t
def B (s h v : ℝ) (j : ℕ) := ∫ t in (s-h)..(s+h), xi s h t * F s h v j t

variable {h : ℝ}
theorem F_cont (s h v : ℝ) (j : ℕ) : Continuous (F s h v j) := by unfold F xi;fun_prop
theorem xi_cont (s h : ℝ) : Continuous (xi s h) := by unfold xi;fun_prop
theorem B_cont (s h v : ℝ) (j : ℕ) : Continuous (fun t => xi s h t*F s h v j t) :=
  (xi_cont _ _).mul (F_cont _ _ _ _)

theorem A_nonneg (hh : 0 < h) (s v : ℝ) (j : ℕ) : 0 ≤ A s h v j := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t ht
  have hu : |xi s h t| ≤ 1 := abs_le.mpr
    ⟨(le_div_iff₀ hh).mpr (by linarith [ht.2]),(div_le_iff₀ hh).mpr (by linarith [ht.1])⟩
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,one_pow] at hv
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hv) _) (exp_pos _).le

theorem xi_deriv (s h t : ℝ) : HasDerivAt (xi s h) (-1/h) t :=
  ((hasDerivAt_id' t).const_sub s).div_const h

theorem F_deriv (hh : 0 < h) (s v t : ℝ) (j : ℕ) :
    HasDerivAt (F s h v (j+1))
      ((2*(j+1:ℝ)*(xi s h t*F s h v j t)-h*v*F s h v (j+1) t)/h) t := by
  refine (((((xi_deriv s h t).pow 2).const_sub 1).pow (j+1)).mul
    (((hasDerivAt_id' t).const_mul (-v)).exp)).congr_deriv ?_
  unfold F
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.pow_apply]
  field_simp
  ring

theorem F_ends (hh : 0 < h) (s v : ℝ) (j : ℕ) :
    F s h v (j+1) (s-h) = 0 ∧ F s h v (j+1) (s+h) = 0 := by
  have hl : xi s h (s-h) = 1 := by unfold xi; field_simp;ring
  have hr : xi s h (s+h) = -1 := by unfold xi; field_simp;ring
  simp [F,hl,hr]

theorem first (hh : 0 < h) (s v : ℝ) (j : ℕ) :
    2*((j:ℝ)+1)*B s h v j = h*v*A s h v (j+1) := by
  have ht := (B_cont s h v j).const_mul (2*((j:ℝ)+1))
  have hu := (F_cont s h v (j+1)).const_mul (h*v)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s-h) (b:=s+h)
    (fun t _ => (F_deriv hh s v t j).const_mul h)
    ((continuous_const.mul ((ht.sub hu).div_const h)).intervalIntegrable _ _)
  rw [(F_ends hh s v j).1,(F_ends hh s v j).2,mul_zero,sub_zero,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    mul_div_cancel₀ _ hh.ne',intervalIntegral.integral_sub (ht.intervalIntegrable _ _)
      (hu.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  exact sub_eq_zero.mp he

theorem second (hh : 0 < h) (s v : ℝ) (j : ℕ) :
    2*((j:ℝ)+1)*A s h v j - (2*(j:ℝ)+3)*A s h v (j+1) =
      h*v*B s h v (j+1) := by
  let w (t : ℝ) := h*xi s h t*F s h v (j+1) t
  have dw (t : ℝ) : HasDerivAt w (2*((j:ℝ)+1)*F s h v j t -
      (2*(j:ℝ)+3)*F s h v (j+1) t - h*v*(xi s h t*F s h v (j+1) t)) t := by
    refine (((xi_deriv s h t).const_mul h).mul (F_deriv hh s v t j)).congr_deriv ?_
    unfold F
    rw [pow_succ (1 - (xi s h t)^2) j]
    field_simp
    ring
  have hl : w (s-h) = 0 := by unfold w; rw [(F_ends hh s v j).1,mul_zero]
  have hr : w (s+h) = 0 := by unfold w; rw [(F_ends hh s v j).2,mul_zero]
  have hu := (F_cont s h v j).const_mul (2*((j:ℝ)+1))
  have hv := (F_cont s h v (j+1)).const_mul (2*(j:ℝ)+3)
  have ht := (B_cont s h v (j+1)).const_mul (h*v)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s-h) (b:=s+h)
    (fun t _ => dw t) (((hu.sub hv).sub ht).intervalIntegrable _ _)
  erw [hl,hr,sub_zero,intervalIntegral.integral_sub ((hu.sub hv).intervalIntegrable _ _)
    (ht.intervalIntegrable _ _),intervalIntegral.integral_sub (hu.intervalIntegrable _ _)
    (hv.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  exact sub_eq_zero.mp he

theorem recurse (hh : 0 < h) (s v : ℝ) (j : ℕ) :
    2*((j:ℝ)+2)*(2*((j:ℝ)+1)*A s h v j - (2*(j:ℝ)+3)*A s h v (j+1)) =
      (h*v)^2*A s h v (j+2) := by
  rw [second hh]
  have he := first hh s v (j+1)
  push_cast at he
  linear_combination h*v*he
end AppendixE.Tilt
noncomputable section
namespace AppendixE.Tilt
open Set Real MeasureTheory
set_option maxHeartbeats 2600000

variable {s h v l r d : ℝ}

theorem ratio_lower (hh : 0 < h) (s : ℝ) (ht : (h*v)^2 ≤ 49) :
    2*(5+(h*v)^2/13)*A s h v 0 ≤ (15+16*(h*v)^2/13)*A s h v 1 := by
  have h0 := recurse hh s v 0
  have h1 := recurse hh s v 1
  have h2 := recurse hh s v 2
  have h3 := recurse hh s v 3
  norm_num at h0 h1 h2 h3
  have hn : 9*A s h v 4 ≤ 8*A s h v 3 := by
    linarith only [h3,mul_nonneg (sq_nonneg (h*v)) (A_nonneg hh s v 5)]
  have ha : 6*A s h v 2 ≤ 13*A s h v 3 := by
    linarith only [h2,mul_le_mul_of_nonneg_left hn (sq_nonneg (h*v)),
      mul_le_mul_of_nonneg_right ht (A_nonneg hh s v 3),A_nonneg hh s v 3]
  have hb : (5+(h*v)^2/13)*A s h v 2 ≤ 4*A s h v 1 := by
    linarith only [h1,mul_le_mul_of_nonneg_left ha (sq_nonneg (h*v))]
  linarith only [congrArg (fun x => (5+(h*v)^2/13)*x) h0,
    mul_le_mul_of_nonneg_left hb (sq_nonneg (h*v))]

def weight (d v t : ℝ) := (M-(t+d)^2)*exp (-v*t)
theorem weight_cont (d v : ℝ) : Continuous (weight d v) := by unfold weight;fun_prop

theorem moment (hh : 0 < h) (s d v : ℝ) :
    (∫ t in (s-h)..(s+h), weight d v t) =
    (M-(s+d)^2-h^2)*A s h v 0+h^2*(1+(s+d)*v)*A s h v 1 := by
  let a := M-(s+d)^2-h^2
  let b := 2*h*(s+d)
  have he : weight d v = fun t => a * F s h v 0 t +
      b*(xi s h t*F s h v 0 t) + h^2*F s h v 1 t := by
    ext t
    unfold F xi weight a b
    field_simp
    ring
  have ha := (F_cont s h v 0).const_mul a
  have hb := (B_cont s h v 0).const_mul b
  have hc := (F_cont s h v 1).const_mul (h^2)
  erw [he,intervalIntegral.integral_add ((ha.add hb).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_add (ha.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _),intervalIntegral.integral_const_mul a,intervalIntegral.integral_const_mul b,
    intervalIntegral.integral_const_mul (h^2)]
  change a*A s h v 0 + b*B s h v 0 + h^2*A s h v 1 = _
  unfold a b
  have ht := first hh s v 0
  norm_num at ht
  linear_combination h*(s+d)*ht

theorem Endpoint.mem {x : ℝ} (hx : Endpoint x) : x ∈ Icc (1.9:ℝ) 4.81 := by
  rcases hx with rfl|rfl <;> norm_num

theorem corners (hl : Endpoint l) (hr : Endpoint r) (hd : d ∈ Icc (0:ℝ) 2.91)
    (hv : v ∈ Icc (d/4.1) (d/2)) : 0 ≤ ∫ t in (-l)..r, weight d v t := by
  let s := (r-l)/2
  let h := (r+l)/2
  have hh : 0 < h := by unfold h; linarith only [hl.mem.1,hr.mem.1]
  have hu : h ≤ 4.81 := by unfold h; linarith only [hl.mem.2,hr.mem.2]
  have hs : -1.455 ≤ s := by unfold s; linarith only [hr.mem.1,hl.mem.2]
  have hp : 0 ≤ v := (div_nonneg hd.1 (by norm_num)).trans hv.1
  have ht : (h*v)^2 ≤ 49 := by
    have hh' := mul_le_mul hu (hv.2.trans (by linarith only [hd.2] : d/2 ≤ 1.455)) hp (by norm_num)
    linarith only [pow_le_pow_left₀ (mul_nonneg hh.le hp) hh' 2]
  have ha : 0 ≤ 1+(s+d)*v := by
    linarith only [mul_le_mul_of_nonneg_right hs hp,mul_le_mul_of_nonneg_right
      (show 2*v ≤ d by linarith only [hv.2]) hp,sq_nonneg (v-1.455/4)]
  rw [show -l = s-h by unfold s h;ring,show r = s+h by unfold s h;ring,moment hh]
  apply nonneg_of_mul_nonneg_left _ (show 0 < 15+16*(h*v)^2/13 by positivity)
  have hpol : 0 ≤ (M-(s+d)^2-h^2)*(15+16*(h*v)^2/13)+
      2*h^2*(1+(s+d)*v)*(5+(h*v)^2/13) := poly hl hr hd hv
  linarith only [mul_nonneg hpol (A_nonneg hh s v 0),
    mul_le_mul_of_nonneg_left (ratio_lower hh s ht) (mul_nonneg (sq_nonneg h) ha)]

#print axioms corners
end AppendixE.Tilt

/-! The smaller endpoint integrals control intermediate widths.
Multiplying by the missing Gaussian factor preserves the sign of
the integral via the constant value of this factor at both roots. -/
noncomputable section
namespace AppendixE.Tilt
open Real Set MeasureTheory
set_option maxHeartbeats 1900000

theorem extend {k a : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hk : k ≤ 2.91)
    (ha : a ∈ Icc (1.9:ℝ) 4.81) (hf : ∀ t, ∃ w ≥ 0, f t = (M-(t-k)^2)*w) :
    ∃ b, Endpoint b ∧ (∫ t in (0:ℝ)..b, f t) ≤ ∫ t in (0:ℝ)..a, f t := by
  have hm : (1.01:ℝ)^2 ≤ M := by norm_num [M]
  rcases _root_.le_total ((a-k)^2) M with hu|hu
  · refine ⟨1.9,Or.inl rfl,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1.9)
      (hc.intervalIntegrable 1.9 a)]
    apply le_add_of_nonneg_right
    apply intervalIntegral.integral_nonneg ha.1
    intro t ht
    obtain ⟨w,hw,he⟩ := hf t
    rw [he]
    refine mul_nonneg (sub_nonneg.mpr ?_) hw
    rcases _root_.le_total t k with hh|hh
    · linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hh)
        (show k-t ≤ 1.01 by linarith only [ht.1,hk]) 2,hm]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hh) (sub_le_sub_right ht.2 k) 2).trans hu
  refine ⟨4.81,Or.inr rfl,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a 4.81)]
  apply add_le_of_nonpos_right
  rw [← neg_nonneg,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg ha.2
  intro t ht
  obtain ⟨w,hw,he⟩ := hf t
  rw [he]
  apply neg_nonneg.mpr
  have ht' : 0 ≤ a-k := by
    by_contra! hd
    have hg := pow_le_pow_left₀ (show 0 ≤ k-a by linarith)
      (show k-a ≤ 1.01 by linarith [ha.1]) 2
    unfold M at hu
    linarith only [hg,hu]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hu.trans (pow_le_pow_left₀ ht' (sub_le_sub_right ht.1 k) 2))) hw

theorem split (d v l r : ℝ) :
    (∫ t in (0:ℝ)..l, weight d v (-t)) + (∫ t in (0:ℝ)..r, weight d v t) =
      ∫ t in (-l)..r, weight d v t := by
  rw [intervalIntegral.integral_comp_neg,neg_zero]
  exact intervalIntegral.integral_add_adjacent_intervals ((weight_cont _ _).intervalIntegrable _ _)
    ((weight_cont _ _).intervalIntegrable _ _)

variable {l r d v : ℝ}
theorem full (hl : l ∈ Icc (1.9:ℝ) 4.81) (hr : r ∈ Icc (1.9:ℝ) 4.81)
    (hd : d ∈ Icc (0:ℝ) 2.91) (hv : v ∈ Icc (d/4.1) (d/2)) :
    0 ≤ ∫ t in (-l)..r, weight d v t := by
  obtain ⟨a,ha,h₁⟩ := extend (k:=d) (f:=fun t => weight d v (-t))
    ((weight_cont d v).comp continuous_id'.neg) hd.2 hl fun t =>
      ⟨exp (-v*(-t)),(exp_pos _).le,by unfold weight;ring⟩
  obtain ⟨b,hb,h₂⟩ := extend (k:=-d) (weight_cont d v) (by linarith [hd.1]) hr fun t =>
    ⟨exp (-v*t),(exp_pos _).le,by unfold weight;ring⟩
  have he := corners ha hb hd hv
  rw [← split] at he ⊢
  exact he.trans (add_le_add h₁ h₂)

theorem promote (d v t : ℝ) :
    exp (-M/50)*weight d v t ≤ (M-(t+d)^2)*exp (-v*t-(t+d)^2/50) := by
  unfold weight
  rw [mul_left_comm,← exp_add]
  rcases _root_.le_total ((t+d)^2) M with he|he
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sub_nonneg.mpr he)
  exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (by linarith)) (sub_nonpos.mpr he)

theorem tilted (hl : l ∈ Icc (1.9:ℝ) 4.81) (hr : r ∈ Icc (1.9:ℝ) 4.81)
    (hd : d ∈ Icc (0:ℝ) 2.91) (hv : v ∈ Icc (d/4.1) (d/2)) :
    0 ≤ ∫ t in (-l)..r, (M-(t+d)^2)*exp (-v*t-(t+d)^2/50) := by
  have hh := mul_nonneg (exp_pos (-M/50)).le (full hl hr hd hv)
  rw [← intervalIntegral.integral_const_mul] at hh
  apply hh.trans
  apply intervalIntegral.integral_mono_on (by linarith [hl.1,hr.1])
    ((continuous_const.mul (weight_cont d v)).intervalIntegrable _ _)
    ((show Continuous (fun t => (M-(t+d)^2)*exp (-v*t-(t+d)^2/50)) by fun_prop).intervalIntegrable _ _)
  exact fun t _ => promote d v t
#print axioms tilted
end AppendixE.Tilt
