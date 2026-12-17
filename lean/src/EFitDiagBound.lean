import EFitDiagonal
import EFitBase
noncomputable section
namespace AppendixE.Fit
open Real AppendixA
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def dv (d : ℝ) := 1.119+0.059*((d-5.8)*50/77)
def cv (d : ℝ) := 0.084-0.059*((d-5.8)*50/77)
def h (d : ℝ) := max 0 (d-7.34)
def diag (d : ℝ) := dv (min d 7.34)+0.14*h d
def cross (d : ℝ) := cv (min d 7.34)

theorem c0 : 1 / √(2*π) ≤ 0.4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_sqrt (show 0 ≤ 2*π by positivity),pi_gt_d2,sqrt_nonneg (2*π)]

theorem phi_cap (x : ℝ) : phi x * E4 x ≤ 0.4 ∧ phi x * E8 x ≤ 0.4 := by
  have hex : E8 x ≤ exp (x^2/2) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by positivity : 0 ≤ x^2/2) 9)
    norm_num [E8,E4,Finset.sum_range_succ,Nat.factorial]
    exact le_of_eq (by ring)
  have hu := mul_le_mul_of_nonneg_left hex (phi_pos x).le
  have hp : phi x * exp (x^2/2) = 1/√(2*π) := by
    unfold phi; rw [div_mul_eq_mul_div,←exp_add,show -(x^2)/2+x^2/2=0 by ring,exp_zero]
  rw [hp] at hu
  have h₄ : E4 x ≤ E8 x := by unfold E8; linarith [sq_nonneg (x^5),sq_nonneg (x^6),sq_nonneg (x^7),sq_nonneg (x^8)]
  exact ⟨(mul_le_mul_of_nonneg_left h₄ (phi_pos x).le).trans (hu.trans c0),hu.trans c0⟩

private theorem cs (x y z : ℝ) : (x+y+z)^2 ≤ (59/48)*(x^2+6*y^2+16*z^2) := by
  linarith only [sq_nonneg (x-6*y),sq_nonneg (x-16*z),sq_nonneg (6*y-16*z)]

private theorem control (x : ℝ) :
    (59/48)*(b2 x^2+6*(a*b3 x)^2+16*(a^2*b4 x)^2) ≤ 0.7*E4 x := by
  rw [← sub_nonneg]
  have he : 0.7*E4 x - (59/48)*(b2 x^2+6*(a*b3 x)^2+16*(a^2*b4 x)^2) =
      x^2 * (0.0016*(x^2-5.5)^2*(x^2+11)+0.2676+0.0052*x^2) +
      (75100154830261/192000000000000 + 1890768669739/48000000000000*x^2 +
        52463270609/96000000000000*x^4+98939889913/48000000000000*x^6 +
        9483870029/192000000000000*x^8) := by
    unfold a b2 b3 b4 E4; ring
  rw [he]; positivity

theorem tangent {t v : ℝ} (ht : Vert t v) (x : ℝ) : phi x * f t v x ^ 2 / 2 ≤ 0.14 := by
  have h₀ : f t v x ^ 2 ≤ 0.7*E4 x := by
    refine (cs _ _ _).trans (le_trans ?_ (control x))
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact le_rfl
    · simp [neg_mul]
    · simp [neg_mul]; positivity
  linarith only [mul_le_mul_of_nonneg_left h₀ (phi_pos x).le,(phi_cap x).1]

theorem diag_cap {t v d : ℝ} (ht : Vert t v) (hd : 5.8 ≤ d) (x : ℝ) :
    phi x * H t v d x ≤ diag d - e t v := by
  have hv : e t v ≤ 1.119 := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [e,a]
  have step (z V : ℝ) (hp : 0 ≤ pol t v z V x) (hm : 1.119 ≤ V) :
      phi x * H t v z x ≤ V - e t v := by
    unfold pol at hp
    linarith only [mul_nonneg (phi_pos x).le hp,
      mul_le_mul_of_nonneg_left (phi_cap x).2 (sub_nonneg.mpr (hv.trans hm))]
  obtain ⟨hl,hu⟩ := diagonal_tests ht x
  rw [show (29/5:ℝ) = 5.8 by norm_num,show (1119/1000:ℝ) = 1.119 by norm_num] at hl
  rw [show (367/50:ℝ) = 7.34 by norm_num,show (589/500:ℝ) = 1.178 by norm_num] at hu
  have hl' := step _ _ hl le_rfl
  have hu' := step _ _ hu (by norm_num)
  unfold diag h
  rcases le_total d 7.34 with hh|hh
  · rw [min_eq_left hh,max_eq_left (sub_nonpos.mpr hh)]
    unfold dv
    unfold H at *
    linarith only [mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hh),
      mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hd)]
  rw [min_eq_right hh,max_eq_right (sub_nonneg.mpr hh)]
  unfold dv
  unfold H at *
  linarith only [hu',mul_le_mul_of_nonneg_left (tangent ht x) (sub_nonneg.mpr hh)]

#print axioms diag_cap
end AppendixE.Fit
