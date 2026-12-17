import EFitTerminalTests
import BTrial

/-! A two-width Gaussian trial for a continuum of binary prices.
The trial center can move independently at each corner. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real MeasureTheory Set AppendixA AppendixB.Trial
set_option maxHeartbeats 3700000
set_option maxRecDepth 7100

def point (c t L x u : ℝ) := exp (u+c*(x-t)^2)+exp (u+c*x^2-L)
def scale (v : ℝ) := v/(2*(v-1))
structure Mix where
  c : ℝ
  d : ℝ
  e : ℝ
  U : ℝ
  V : ℝ
  W : ℝ
def Mix.eval (B : Mix) (t L x u : ℝ) :=
  B.U*point B.c t L x u+B.V*point B.d t L x u+B.W*point B.e t L x u

structure Valid (B : Mix) : Prop where
  signs : 0 ≤ B.c ∧ 0 ≤ B.d ∧ 0 ≤ B.e ∧ 0 ≤ B.U ∧ 0 ≤ B.V ∧ 0 ≤ B.W
  bound : ∀ t L x u : ℝ, 0 < t → t^2*exp u ≤ End.binary t L * B.eval t L x u

theorem binary_pair (t L : ℝ) : End.binary t L = AppendixB.pair (fun _ => exp L) t := by
  rw [End.binary,←integral_const_mul,AppendixB.pair]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hv := phi_pos y
  have ht := phi_pos (y-t)
  unfold End.W
  field_simp; ring

theorem weight (L : ℝ) : Weight (fun _ => exp L) (exp (-L)) 0 :=
  ⟨(exp_pos _).le,le_rfl,fun _ => exp_pos _,measurable_const,fun _ => by simp [exp_neg]⟩

def trial (q r x t : ℝ) : Test := ⟨q,x/t,r,x/t,1/2⟩

theorem power {q r t : ℝ} (ht : 0 < t) (hr : 1 < q+r) (x z : ℝ) :
    AppendixB.Trial.rate q (x/t) r (x/t) 1 z*t^2 = scale (q+r)*(x-z*t)^2 := by
  have he := sub_pos.mpr hr
  unfold AppendixB.Trial.rate scale
  field_simp
  ring

theorem block_formula {q r t : ℝ} (ht : 0 < t) (hr : 1 < q+r) (x L u : ℝ) :
    exp u * block (exp (-L)) 0 q (x/t) r (x/t) 0 (t^2) =
      point (scale (q+r)) t L x u / √(q+r-1) := by
  simp only [block,entry,zero_mul,zero_div,add_zero,sub_zero,zero_add,power ht hr,
    one_mul,mul_add,mul_div_assoc',←exp_add,point]
  rw [show u+(-L+scale (q+r)*x^2)=u+scale (q+r)*x^2-L by ring,add_div]

theorem test_row {v c N a E : ℝ} (hv : 1 < v) (ha : 0 ≤ a) (he : 0 ≤ E)
    (_hn : 0 ≤ N) (_hm : 0 ≤ c) (hi : c^2 ≤ (a*N^2)^2*(v-1)) :
    c * (E/√(v-1)) ≤ a*E*N^2 := by
  have hh : c ≤ a*N^2*√(v-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by linarith)]
    exact hi
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh he]

theorem build {q r U V W Q R : ℝ} (hq : 1/2 < q) (hr : 1/2 < r)
    (hU : 0 < U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hQ : 0 < Q) (hR : 0 < R)
    (hq' : Q^2*q ≤ 1) (hr' : R^2*r ≤ 1)
    (hu : ((1/2:ℝ)^2)^2 ≤ (U*(1/2*Q+R)^2)^2*(q+q-1))
    (hv : (1:ℝ)^2 ≤ (V*(1/2*Q+R)^2)^2*(q+r-1))
    (hw : (1:ℝ)^2 ≤ (W*(1/2*Q+R)^2)^2*(r+r-1)) :
    Valid ⟨scale (q+q),scale (q+r),scale (r+r),U,V,W⟩ := by
  have h₁ : 1 < q+q := by linarith
  have h₂ : 1 < q+r := by linarith
  have h₃ : 1 < r+r := by linarith
  have hp (v : ℝ) (h : 1 < v) : 0 ≤ scale v := by unfold scale;positivity
  refine ⟨⟨hp _ h₁,hp _ h₂,hp _ h₃,hU.le,hV,hW⟩,?_⟩
  intro t L x u ht
  let D : Mix := ⟨scale (q+q),scale (q+r),scale (r+r),U,V,W⟩
  let T := trial q r x t
  have hT : Good T := ⟨hq,hr,by norm_num [T,trial]⟩
  have h₄ : 1/2*Q+R ≤ AppendixB.Trial.mass T := by
    have rt (y w : ℝ) (h : 1/2 < y) (hi : w^2*y ≤ 1) : w ≤ 1/√y := by
      have hy : 0 < y := by linarith
      rw [le_div_iff₀ (by positivity)]
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,sq_sqrt hy.le,one_pow];exact hi
    exact add_le_add (mul_le_mul_of_nonneg_left (rt q Q hq hq') (by norm_num)) (rt r R hr hr')
  have hD : 0 < D.eval t L x u := by unfold D Mix.eval point;dsimp only;positivity
  have hM : exp u * form (exp (-L)) 0 T 0 (t^2) ≤ D.eval t L x u * (AppendixB.Trial.mass T)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₄ 2) hD.le)
    have hp (c : ℝ) : 0 ≤ point c t L x u := by unfold point;positivity
    have hu' := test_row h₁ hU.le (hp (scale (q+q))) (by positivity) (by norm_num) hu
    have hv' := test_row h₂ hV (hp (scale (q+r))) (by positivity) (by norm_num) hv
    have hw' := test_row h₃ hW (hp (scale (r+r))) (by positivity) (by norm_num) hw
    simp only [D,T,trial,form,Mix.eval,mul_add,mul_left_comm (exp u),block_formula ht h₁,
      block_formula ht h₂,block_formula ht h₃]
    linarith only [hu',hv',hw']
  have hh : form (exp (-L)) 0 T 0 (t^2) ≤ D.eval t L x u/exp u*(AppendixB.Trial.mass T)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_comm];exact hM
  have ht' := lower (weight L) hT (div_pos hD (exp_pos u)) hh
  rw [zero_mul,neg_zero,exp_zero,mul_one,div_div_eq_mul_div,div_le_iff₀ hD,←binary_pair] at ht'
  exact ht'

#print axioms build
end AppendixE.Fit.GT
