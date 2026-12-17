import Branch
import AElement

/-! D.5 one-sign inequalities by three vertex comparisons. -/
noncomputable section
namespace AppendixD.Switch
open Real Set
set_option maxHeartbeats 1600000

def J (x : ℝ) := (1+x/2+(x/2)^2/2+(x/2)^3/6)^2

private theorem J_le {x : ℝ} (hx : 0 ≤ x) : J x ≤ exp x := by
  have h := pow_le_pow_left₀ (by positivity) (AppendixA.exp_three (x/2)) 2
  rwa [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(x/2) = x by norm_num; ring] at h

private theorem negative_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 1 ≤ (J x-1)*(J y-1)) (hh : 1 ≤ J y) :
    exp (-x)+exp (-y) ≤ 1 := by
  have he := h.trans (mul_le_mul (sub_le_sub_right (J_le hx) 1)
    (sub_le_sub_right (J_le hy) 1) (sub_nonneg.mpr hh)
    (sub_nonneg.mpr (one_le_exp_iff.mpr hx)))
  rw [exp_neg,exp_neg]
  have hp := exp_pos x
  have hq := exp_pos y
  field_simp
  linarith only [he]

private theorem vertex {u m A C b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 1 ≤ (J x-1)*(J y-1)) (hh : 1 ≤ J y)
    (h1 : A+(u-m)*b ≤ -x) (h2 : C+b^2/2-m*b ≤ -y) :
    Branch.test u m A C b ≤ 1 :=
  le_trans (add_le_add (exp_le_exp.mpr h1) (exp_le_exp.mpr h2)) (negative_pair hx hy h hh)

def Good (u m A C l d L c : ℝ) :=
  0 ≤ u ∧ 0 < l ∧ 0 ≤ L ∧ 0 < c ∧ A+(u-m)*l ≤ 0 ∧ u ≤ m ∧
  Branch.test u m A C l ≤ 1 ∧ Branch.test u m A C d ≤ 1 ∧
  Branch.test u m A (C-(1/6)*c) (d+L*c) ≤ 1

theorem good_low : Good (5/8) 2.418 4.18 1.50 2.58 4.04 0.098 2.70 := by
  unfold Good
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · apply vertex (x:=0.44) (y:=1.41) <;> norm_num [J]
  · apply vertex (x:=2.73) (y:=0.093) <;> norm_num [J]
  · apply vertex (x:=2.73) (y:=0.093) <;> norm_num [J]

theorem good_high : Good (5/8) 2.418 4.18 1 2.43 4.19 0.133 2.08 := by
  unfold Good
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · apply vertex (x:=0.176) (y:=1.92) <;> norm_num [J]
  · apply vertex (x:=2.73) (y:=0.093) <;> norm_num [J]
  · apply vertex (x:=2.73) (y:=0.093) <;> norm_num [J]

theorem good_next : Good (7/4) 3 3.64 2.20 3.82 5.10 0.047 2.70 := by
  unfold Good
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · apply vertex (x:=0.44) (y:=1.41) <;> norm_num [J]
  · apply vertex (x:=2.73) (y:=0.093) <;> norm_num [J]
  · apply vertex (x:=2.73) (y:=0.093) <;> norm_num [J]

def oldWeight (y c C : ℝ) := (Ioo (y-c) (y+2.20)).indicator
  (fun x => exp (C-max (y-x) 0/6))

theorem sign_test {u m A C l d L c c₀ y x b : ℝ} (h : Good u m A C l d L c)
    (hc : c₀ ≤ c) (hb : l ≤ b)
    (hd : x ∈ Ioo (y-c₀) (y+2.20) → b ≤ d + L*max (y-x) 0) :
    0 ≤ b ∧ 0 ≤ oldWeight y c₀ C x ∧
      exp (A+(u-m)*b) + oldWeight y c₀ C x*exp (b^2/2-m*b) ≤ 1 := by
  obtain ⟨_,hl,_,hpc,ha,hu,h₁,h₂,h₃⟩ := h
  refine ⟨hl.le.trans hb,?_⟩
  unfold oldWeight
  by_cases hx : x ∈ Ioo (y-c₀) (y+2.20)
  · rw [indicator_of_mem hx]
    refine ⟨(exp_pos _).le,?_⟩
    have hh : max (y-x) 0 ∈ Icc 0 c :=
      ⟨le_max_right _ _,max_le (by linarith only [hc,hx.1]) hpc.le⟩
    have ht := Branch.vertices (r:=1/6) (by norm_num) hh ⟨hb,hd hx⟩ h₁ h₂ h₃
    unfold Branch.test at ht
    rw [← exp_add,show C-max (y-x) 0/6+(b^2/2-m*b) =
      C-1/6*max (y-x) 0+b^2/2-m*b by ring]
    exact ht
  rw [indicator_of_notMem hx,zero_mul,add_zero]
  have ht := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)
  exact ⟨le_rfl,exp_le_one_iff.mpr (by linarith only [ha,ht])⟩

#print axioms good_low
#print axioms good_high
#print axioms good_next
#print axioms sign_test
end AppendixD.Switch
