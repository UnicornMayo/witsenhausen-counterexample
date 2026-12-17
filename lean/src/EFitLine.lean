import EFitPlane

/-! The loss divided by the backward support is dominated by a
separately convex average of exponentials. A single quadratic padding
0.0024*(z−z₀)^2 makes the exponent convex in z. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real MeasureTheory Set Stop
set_option maxHeartbeats 2700000
set_option maxRecDepth 8000

def arc (u₀ h₀ q₀ κ k x₀ t x : ℝ) :=
  2*((h₀+k*x)/u₀-1)+κ*(x-x₀)^2-(q₀+x)*(h₀+k*x)/25*t-(h₀+k*x)^2/50*t^2

theorem convex_arc (u₀ h₀ q₀ x₀ : ℝ) {κ k t : ℝ}
    (hk : 0 ≤ κ-k*t/25-k^2*t^2/50) :
    ConvexOn ℝ univ (arc u₀ h₀ q₀ κ k x₀ t) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hu
  simp only [smul_eq_mul,arc]
  rw [show a=1-b by linarith only [hu]] at ha ⊢
  linear_combination (mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))) hk)

namespace Frame
variable (c : Frame ℝ)

def j (z r : ℝ) := if c.sharp then earlyH z r else 6
def level (z r : ℝ) := earlyL (c.j z r)+0.0107/2-c.A z r
def θ (z r : ℝ) := c.level z r+2*(h z r/h c.z₀ c.r₀-1)+0.0024*(z-c.z₀)^2
def E (z r t : ℝ) := c.θ z r-u z r*t-v z r*t^2

theorem level_mix {x y z r s w a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hj : c.j z w = a*c.j x r+b*c.j y s) (hA : c.A z w = a*c.A x r+b*c.A y s) :
    c.level z w ≤ a*c.level x r+b*c.level y s := by
  have hh := earlyL_convex.2 (mem_univ (c.j x r)) (mem_univ (c.j y s)) ha hb hab
  simp only [smul_eq_mul] at hh
  unfold level; rw [hj,hA]
  linarith only [hab,hh]

theorem convex_z {r t : ℝ} (hr : r ∈ Icc 2.16 4.81) (ht : t ∈ Icc 0 1) :
    ConvexOn ℝ univ (fun z => c.E z r t) := by
  let k := 0.052+0.0008*r
  have hk : 0 ≤ k ∧ k ≤ 0.056 := by unfold k;constructor <;> linarith only [hr.1,hr.2]
  have hh := mul_le_mul hk.2 ht.2 ht.1 (by norm_num)
  have hd : 0 ≤ 0.0024-k*t/25-k^2*t^2/50 := by
    linarith only [hh,pow_le_pow_left₀ (mul_nonneg hk.1 ht.1) hh 2]
  let h₀ := 5.115+0.277*r-r
  have hv (z : ℝ) : c.E z r t = c.level z r+arc (h c.z₀ c.r₀) h₀ r 0.0024 k c.z₀ t z := by
    have h' : h z r=h₀+k*z := by unfold h earlyH h₀ k;ring
    unfold E θ u v arc;rw [h'];ring
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hu
  have hm := (convex_arc (h c.z₀ c.r₀) h₀ r c.z₀ hd).2 (mem_univ x) (mem_univ y) ha hb hu
  simp only [smul_eq_mul,hv] at hm ⊢
  have hl : c.level (a*x+b*y) r ≤ a*c.level x r+b*c.level y r := by
    apply c.level_mix ha hb hu
    · unfold j earlyH;split <;> rw [show a=1-b by linarith only [hu]] <;> ring
    unfold A u₁ u₂;rw [show a=1-b by linarith only [hu]];ring
  linarith only [hm,hl]

theorem convex_r {z t : ℝ} (hz : z ∈ Icc 7.30 17) (ht : t ∈ Icc 0 1) :
    ConvexOn ℝ univ (fun r => c.E z r t) := by
  let k := -0.723+0.0008*z
  have hk : 0 ≤ -k ∧ -k ≤ 1 := by unfold k;constructor <;> linarith only [hz.1,hz.2]
  have hh := mul_le_mul hk.2 ht.2 ht.1 zero_le_one
  have hd : 0 ≤ 0-k*t/25-k^2*t^2/50 := by
    linarith only [mul_nonneg hk.1 ht.1,mul_nonneg (mul_nonneg hk.1 ht.1) (sub_nonneg.mpr hh)]
  let h₀ := 5.115+0.052*z
  let d := 0.0024*(z-c.z₀)^2
  have hv (r : ℝ) : c.E z r t = c.level z r+arc (h c.z₀ c.r₀) h₀ z 0 k 0 t r + d := by
    have h' : h z r=h₀+k*r := by unfold h earlyH h₀ k;ring
    unfold E θ u v arc d;rw [h'];ring
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hu
  have hm := (convex_arc (h c.z₀ c.r₀) h₀ z 0 hd).2 (mem_univ x) (mem_univ y) ha hb hu
  simp only [smul_eq_mul,hv] at hm ⊢
  have hl : c.level z (a*x+b*y) ≤ a*c.level z x+b*c.level z y := by
    apply c.level_mix ha hb hu
    · unfold j earlyH;split <;> rw [show a=1-b by linarith only [hu]] <;> ring
    unfold A u₁ u₂;rw [show a=1-b by linarith only [hu]];ring
  linarith only [hm,hl,congrArg (fun s => s*d) hu]

#print axioms convex_z
#print axioms convex_r
end Frame
end AppendixE.Fit.Gauge
