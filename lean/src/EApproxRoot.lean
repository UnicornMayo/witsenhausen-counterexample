import EQuarticRoot

noncomputable section
namespace AppendixE.Exact
open Sign Set Ref
set_option maxHeartbeats 2500000

variable {e : Edge} {f : Face} {t : Z}

def anchor (f : Face) (z : ℝ) (t : Z) := atX (f.X z) (ofCheb t S)
def target (f : Face) (z : ℝ) (t : Z) := atX (f.X z) (root f t)

theorem valid_width (h : f.Valid e) : 0 ≤ e.width ∧ e.width ≤ 1.3 := by
  have hp : 0.6 * max e.z 0 * (e.z-10) ≤ 0.6*17*7 := by
    have ht : e.z ≤ 17 := by cases f <;> simp [Face.Valid,Face.lo,Face.hi] at h <;> linarith [h.2]
    by_cases he : e.z ≤ 10
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
        (show (0:ℝ) ≤ 0.6 by norm_num) (le_max_right e.z 0)) (sub_nonpos.mpr he)]
    rw [max_eq_left (by linarith)]
    linarith only [mul_le_mul ht (show e.z-10 ≤ 7 by linarith) (show 0 ≤ e.z-10 by linarith)
      (show (0:ℝ) ≤ 17 by norm_num)]
  have hn : -15 ≤ 0.6 * max e.z 0 * (e.z-10) := by
    rcases _root_.le_total e.z 0 with ha|ha
    · rw [max_eq_right ha];norm_num
    rw [max_eq_left ha]
    linarith only [sq_nonneg (e.z-5)]
  unfold Edge.width Edge.floor
  constructor <;> linarith only [hn,hp]

structure Verified (f : Face) (t : Z) : Prop where
  size : norm t*100 ≤ S*45
  residual : ∀ x ∈ Icc (-1:ℝ) 1,
    |atX x (Exact.residual (site f) (root f t))| ≤ 1/10^14

theorem estimate (h : f.Valid e) (he : Admissible e) (hv : Verified f t) :
    |target f e.z t - delta e.z| ≤ 2/10^14 ∧ target f e.z t ∈ Icc (6.1:ℝ) 8.26 := by
  have hs : 0 < S := by decide
  have ht : |anchor f e.z t| ≤ 0.45 := by
    unfold anchor
    rw [at_cheb (Face.domain h),abs_div,Nat.abs_cast,div_le_iff₀ (by exact_mod_cast hs)]
    apply (series_bound _ _ _).trans
    have hh : (norm t:ℝ)*100 ≤ (S:ℝ)*45 := by exact_mod_cast hv.size
    linarith only [hh]
  have hh : target f e.z t = 8.26 + e.width*(anchor f e.z t-1) := by
    simp only [target,root,at_plus,at_times,at_minus,at_rat,width_eq h,anchor]
    push_cast
    ring
  have hb := valid_width h
  have hl : target f e.z t ∈ Icc (6.1:ℝ) 8.26 := by
    rw [hh]
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    have hm := mul_le_mul hb.2 (show 1-anchor f e.z t ≤ 1.45 by linarith)
      (show 0 ≤ 1-anchor f e.z t by linarith) (show (0:ℝ) ≤ 1.3 by norm_num)
    exact ⟨by linarith only [hm],by linarith only [mul_nonpos_of_nonneg_of_nonpos hb.1 (show anchor f e.z t-1 ≤ 0 by linarith)]⟩
  have hr := hv.residual _ (Face.domain h)
  rw [quartic_eq] at hr
  exact ⟨solve_root he.within.mean hl hr,hl⟩

theorem approximate (h : f.Valid e) (he : Admissible e) (hv : Verified f t) :
    mu e.z*(e.d-delta e.z)^2 ≤
    mu e.z*e.width^2*(e.Y-anchor f e.z t)^2+1/10^13 := by
  obtain ⟨ht,hl⟩ := estimate h he hv
  have hs : e.d-target f e.z t = e.width*(e.Y-anchor f e.z t) := by
    have hh : target f e.z t = 8.26 + e.width*(anchor f e.z t-1) := by
      simp only [target,root,at_plus,at_times,at_minus,at_rat,width_eq h,anchor]
      push_cast
      ring
    rw [hh,Edge.Y,mul_sub e.width ((e.d-e.center)/e.width),mul_div_cancel₀ _ he.width.ne']
    unfold Edge.width Edge.center
    ring
  have hb : |mu e.z| ≤ 0.1 := by
    have hu : 0 ≤ (e.z/17)^2 := sq_nonneg _
    have hu' : (e.z/17)^2 ≤ 1 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) he.within.small 2
      rw [sq_abs] at hh
      linarith only [hh]
    have hm := pow_le_one₀ (sub_nonneg.mpr hu') (sub_le_self (1:ℝ) hu) (n:=3)
    unfold mu
    exact abs_le.mpr ⟨by linarith only [pow_nonneg (sub_nonneg.mpr hu') 3],by linarith only [hm]⟩
  have ha : |(e.d-delta e.z)+(e.d-target f e.z t)| ≤ 6 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith only [hl.2,h₁,he.within.gap.1],
      by linarith only [hl.1,h₂,he.within.gap.2]⟩
  have hr := mul_le_mul (mul_le_mul hb ht (abs_nonneg _) (by norm_num))
    ha (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at hr
  rw [mul_assoc (mu _),← mul_pow,← hs]
  linarith only [(abs_le.mp hr).2]

#print axioms approximate
end AppendixE.Exact
