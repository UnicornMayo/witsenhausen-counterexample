import BWallCore
import AFinishExp

/-! Continuous binary bounds by a tangent and at most one change of curvature. -/
noncomputable section
namespace AppendixB
open Real Wall AppendixA AppendixA.Finish
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

lemma bracket {x a b : ℝ} (ha : 0 ≤ trial x) (hl : a ≤ trial x^32)
    (hb : 0 < b) (ht : 0 ≤ trial (-x)) (hu : 1 ≤ b*trial (-x)^32) :
    a ≤ exp (-x) ∧ exp (-x) ≤ b := by
  refine ⟨hl.trans ?_,exp_upper hb ht hu⟩
  have h : trial x ≤ exp (-x/32) := exp_three _
  have h' := pow_le_pow_left₀ ha h 32
  rwa [← exp_nat_mul,show (↑(32:ℕ):ℝ)*(-x/32) = -x by norm_num; ring] at h'

private lemma e0 :
    5422651/10000000 ≤ exp (-(0.153*(2)^2)) ∧ exp (-(0.153*(2)^2)) ≤ 5422654/10000000 := by
  apply bracket <;> norm_num [trial]

private lemma e1 :
    2019896/10000000 ≤ exp (-(0.153*(97/30)^2)) ∧ exp (-(0.153*(97/30)^2)) ≤ 2019931/10000000 := by
  apply bracket <;> norm_num [trial]

theorem early {d : ℝ} (hl : 2 ≤ d) (hu : d ≤ 97/30) :
    0.82 - 0*d < d^2 * exp (-(0.153*d^2)) / 2.573 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.153 (2.573*0.82) (-2.573*0) d := by
    refine short (by norm_num) (by norm_num) (by norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_
    · unfold gap; linarith only [e0.1]
    · unfold gap; linarith only [e1.1]
  unfold gap at h
  linarith only [h]

private lemma e2 :
    1162989/10000000 ≤ exp (-(0.153*(3.75)^2)) ∧ exp (-(0.153*(3.75)^2)) ≤ 1163053/10000000 := by
  apply bracket <;> norm_num [trial]

theorem middle {d : ℝ} (hl : 97/30 ≤ d) (hu : d ≤ 3.75) :
    1.984 - 0.36*d < d^2 * exp (-(0.153*d^2)) / 2.573 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.153 (2.573*1.984) (-2.573*0.36) d := by
    refine short (by norm_num) (by norm_num) (by norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_
    · unfold gap; linarith only [e1.1]
    · unfold gap; linarith only [e2.1]
  unfold gap at h
  linarith only [h]

private lemma e3 :
    1283301/10000000 ≤ exp (-(0.146*(3.75)^2)) ∧ exp (-(0.146*(3.75)^2)) ≤ 1283360/10000000 := by
  apply bracket <;> norm_num [trial]

private lemma e4 :
    829801/10000000 ≤ exp (-(0.146*(4.129)^2)) ∧ exp (-(0.146*(4.129)^2)) ≤ 829883/10000000 := by
  apply bracket <;> norm_num [trial]

theorem late {d : ℝ} (hl : 3.75 ≤ d) (hu : d ≤ 5.86) :
    1.984 - 0.36*d < d^2 * exp (-(0.146*d^2)) / 2.835 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.146 (2.835*1.984) (-2.835*0.36) d := by
    refine wall (p:=4.129) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_ ?_
    · unfold gap; linarith only [e3.1]
    · unfold gap speed; linarith only [e4.1,e4.2]
    · unfold gap speed; linarith only [e4.1,e4.2]
  unfold gap at h
  linarith only [h]

private lemma e5 :
    761157/10000000 ≤ exp (-(0.146*(4.2)^2)) ∧ exp (-(0.146*(4.2)^2)) ≤ 761244/10000000 := by
  apply bracket <;> norm_num [trial]

private lemma e6 :
    224211/10000000 ≤ exp (-(0.146*(5.1)^2)) ∧ exp (-(0.146*(5.1)^2)) ≤ 224331/10000000 := by
  apply bracket <;> norm_num [trial]

theorem quadratic {d : ℝ} (hl : 4.2 ≤ d) (hu : d ≤ 5.86) :
    1.35 - 0.225*d < d^2 * exp (-(0.146*d^2)) / 2.835 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.146 (2.835*1.35) (-2.835*0.225) d := by
    refine wall (p:=5.1) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_ ?_
    · unfold gap; linarith only [e5.1]
    · unfold gap speed; linarith only [e6.1,e6.2]
    · unfold gap speed; linarith only [e6.1,e6.2]
  unfold gap at h
  linarith only [h]

private lemma e7 :
    2099375/10000000 ≤ exp (-(0.111*(3.75)^2)) ∧ exp (-(0.111*(3.75)^2)) ≤ 2099407/10000000 := by
  apply bracket <;> norm_num [trial]

private lemma e8 :
    640237/10000000 ≤ exp (-(0.111*(4.976)^2)) ∧ exp (-(0.111*(4.976)^2)) ≤ 640331/10000000 := by
  apply bracket <;> norm_num [trial]

theorem wall₃ {d : ℝ} (hl : 3.75 ≤ d) (hu : d ≤ 5.2) :
    2.30 - 0.36*d < d^2 * exp (-(0.111*d^2)) / 3.095 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.111 (3.095*2.30) (-3.095*0.36) d := by
    refine wall (p:=4.976) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_ ?_
    · unfold gap; linarith only [e7.1]
    · unfold gap speed; linarith only [e8.1,e8.2]
    · unfold gap speed; linarith only [e8.1,e8.2]
  unfold gap at h
  linarith only [h]

private lemma e9 :
    263279/10000000 ≤ exp (-(0.1345*(5.2)^2)) ∧ exp (-(0.1345*(5.2)^2)) ≤ 263398/10000000 := by
  apply bracket <;> norm_num [trial]

private lemma e10 :
    172977/10000000 ≤ exp (-(0.1345*(5.492)^2)) ∧ exp (-(0.1345*(5.492)^2)) ≤ 173098/10000000 := by
  apply bracket <;> norm_num [trial]

theorem wall₄ {d : ℝ} (hl : 5.2 ≤ d) (hu : d ≤ 5.7) :
    2.30 - 0.36*d < d^2 * exp (-(0.1345*d^2)) / 1.614 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.1345 (1.614*2.30) (-1.614*0.36) d := by
    refine wall (p:=5.492) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_ ?_
    · unfold gap; linarith only [e9.1]
    · unfold gap speed; linarith only [e10.1,e10.2]
    · unfold gap speed; linarith only [e10.1,e10.2]
  unfold gap at h
  linarith only [h]

private lemma e11 :
    102372/10000000 ≤ exp (-(0.141*(5.7)^2)) ∧ exp (-(0.141*(5.7)^2)) ≤ 102489/10000000 := by
  apply bracket <;> norm_num [trial]

theorem wall₅ {d : ℝ} (hl : 5.7 ≤ d) (hu : d ≤ 6.4) :
    2.30 - 0.36*d < d^2 * exp (-(0.141*d^2)) / 1.32 := by
  rw [lt_div_iff₀ (by norm_num)]
  have h : 0 < gap 0.141 (1.32*2.30) (-1.32*0.36) d := by
    refine wall (p:=5.7) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) ⟨hl,hu⟩ (by norm_num) ?_ ?_ ?_
    · unfold gap; linarith only [e11.1]
    · unfold gap speed; linarith only [e11.1,e11.2]
    · unfold gap speed; linarith only [e11.1,e11.2]
  unfold gap at h
  linarith only [h]

theorem wall₁ {d : ℝ} (hl : 2 ≤ d) (hu : d ≤ 3.75) :
    min 0.82 (1.984-0.36*d) < d^2 * exp (-(0.153*d^2)) / 2.573 := by
  rcases le_total d (97/30) with h|h
  · exact lt_of_le_of_lt (min_le_left _ _) (by simpa using early hl h)
  · exact lt_of_le_of_lt (min_le_right _ _) (middle h hu)

theorem wall₂ {d : ℝ} (hl : 3.75 ≤ d) (hu : d ≤ 5.86) :
    min 0.82 (1.984-0.36*d) < d^2 * exp (-(0.146*d^2)) / 2.835 :=
  lt_of_le_of_lt (min_le_right _ _) (late hl hu)

theorem quad₂ {d : ℝ} (hl : 4.2 ≤ d) (hu : d ≤ 5.86) :
    0.34+0.04*d*(4.4-d) < d^2 * exp (-(0.146*d^2)) / 2.835 := by
  linarith only [quadratic hl hu,sq_nonneg (d-5.0125)]

#print axioms wall₁
#print axioms wall₂
#print axioms quad₂
#print axioms wall₃
#print axioms wall₄
#print axioms wall₅
end AppendixB
