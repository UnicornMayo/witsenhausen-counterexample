import BWall

/-! Scalar comparisons. On the first four intervals the exponential
lower bound is concave. The final two use a tangent beyond the change
of curvature. The two near-branch bounds majorize the required
quadratic by its tangents at 1.5 and 3. -/
noncomputable section
namespace AppendixD.Binary
open Real AppendixB AppendixB.Wall AppendixA.Finish
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

private theorem l₁ : 0.6462943 ≤ exp (-(0.194*1.5^2)) ∧
    exp (-(0.194*1.5^2)) ≤ 0.6462947 := by
  apply bracket <;> norm_num [trial]

private theorem r₁ : 0.3745138 ≤ exp (-(0.194*2.25^2)) ∧
    exp (-(0.194*2.25^2)) ≤ 0.374515 := by
  apply bracket <;> norm_num [trial]

theorem support₁ {d : ℝ} (hl : 1.5 ≤ d) (hu : d ≤ 2.25) :
    0.6425 + 0.232*d < d^2 * exp (-(0.194*d^2)) / 1.46 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.194 (1.46*0.6425) (1.46*(0.232)) d := by
    refine short (by norm_num) (by norm_num) (by norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_
    · unfold gap; linarith only [l₁.1]
    · unfold gap; linarith only [r₁.1]
  unfold gap at h
  linarith only [h]
#print axioms support₁

private theorem l₂ : 0.460905 ≤ exp (-(0.153*2.25^2)) ∧
    exp (-(0.153*2.25^2)) ≤ 0.4609057 := by
  apply bracket <;> norm_num [trial]

private theorem r₂ : 0.2471554 ≤ exp (-(0.153*3.0225^2)) ∧
    exp (-(0.153*3.0225^2)) ≤ 0.2471581 := by
  apply bracket <;> norm_num [trial]

theorem support₂ {d : ℝ} (hl : 2.25 ≤ d) (hu : d ≤ 3.0225) :
    0.9125 + 0.112*d < d^2 * exp (-(0.153*d^2)) / 1.76 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.153 (1.76*0.9125) (1.76*(0.112)) d := by
    refine short (by norm_num) (by norm_num) (by norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_
    · unfold gap; linarith only [l₂.1]
    · unfold gap; linarith only [r₂.1]
  unfold gap at h
  linarith only [h]
#print axioms support₂

private theorem l₃ : 0.2462539 ≤ exp (-(0.1534*3.0225^2)) ∧
    exp (-(0.1534*3.0225^2)) ≤ 0.2462566 := by
  apply bracket <;> norm_num [trial]

private theorem r₃ : 0.1610792 ≤ exp (-(0.1534*3.45^2)) ∧
    exp (-(0.1534*3.45^2)) ≤ 0.161084 := by
  apply bracket <;> norm_num [trial]

theorem support₃ {d : ℝ} (hl : 3.0225 ≤ d) (hu : d ≤ 3.45) :
    2.50235 - 0.423*d < d^2 * exp (-(0.1534*d^2)) / 1.836 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.1534 (1.836*2.50235) (1.836*(-0.423)) d := by
    refine short (by norm_num) (by norm_num) (by norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_
    · unfold gap; linarith only [l₃.1]
    · unfold gap; linarith only [r₃.1]
  unfold gap at h
  linarith only [h]
#print axioms support₃

private theorem l₄ : 0.168733 ≤ exp (-(0.1495*3.45^2)) ∧
    exp (-(0.1495*3.45^2)) ≤ 0.1687376 := by
  apply bracket <;> norm_num [trial]

private theorem r₄ : 0.1154624 ≤ exp (-(0.1495*3.8^2)) ∧
    exp (-(0.1495*3.8^2)) ≤ 0.1154691 := by
  apply bracket <;> norm_num [trial]

theorem support₄ {d : ℝ} (hl : 3.45 ≤ d) (hu : d ≤ 3.8) :
    2.78515 - 0.505*d < d^2 * exp (-(0.1495*d^2)) / 1.921 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.1495 (1.921*2.78515) (1.921*(-0.505)) d := by
    refine short (by norm_num) (by norm_num) (by norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_
    · unfold gap; linarith only [l₄.1]
    · unfold gap; linarith only [r₄.1]
  unfold gap at h
  linarith only [h]
#print axioms support₄

private theorem l₅ : 0.1223282 ≤ exp (-(0.1455*3.8^2)) ∧
    exp (-(0.1455*3.8^2)) ≤ 0.1223346 := by
  apply bracket <;> norm_num [trial]

private theorem r₅ : 0.0883145 ≤ exp (-(0.1455*4.084^2)) ∧
    exp (-(0.1455*4.084^2)) ≤ 0.0883226 := by
  apply bracket <;> norm_num [trial]

theorem support₅ {d : ℝ} (hl : 3.8 ≤ d) (hu : d ≤ 4.61) :
    2.78515 - 0.505*d < d^2 * exp (-(0.1455*d^2)) / 2.037 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.1455 (2.037*2.78515) (2.037*(-0.505)) d := by
    refine wall (p:=4.084) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_ ?_
    · unfold gap; linarith only [l₅.1]
    · unfold gap speed; linarith only [r₅.1,r₅.2]
    · unfold gap speed; linarith only [r₅.1,r₅.2]
  unfold gap at h
  linarith only [h]
#print axioms support₅

private theorem l₆ : 0.0483861 ≤ exp (-(0.1425*4.61^2)) ∧
    exp (-(0.1425*4.61^2)) ≤ 0.0483968 := by
  apply bracket <;> norm_num [trial]

theorem support₆ {d : ℝ} (hl : 4.61 ≤ d) (hu : d ≤ 5.0375) :
    2.6441 - 0.47*d < d^2 * exp (-(0.1425*d^2)) / 2.15 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.1425 (2.15*2.6441) (2.15*(-0.47)) d := by
    refine wall (p:=4.61) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_ ?_
    · unfold gap; linarith only [l₆.1]
    · unfold gap speed; linarith only [l₆.1,l₆.2]
    · unfold gap speed; linarith only [l₆.1,l₆.2]
  unfold gap at h
  linarith only [h]
#print axioms support₆
end AppendixD.Binary
