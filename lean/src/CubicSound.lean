import SourceCubic
import Receipts

namespace CubicBox
open AppendixC.Source.Cubic
set_option maxHeartbeats 1500000

/-- Test the endpoint or compare the square of the full remaining slack
with the radicand. There is no trust in the root approximation. -/
theorem bound {p q r T c : ℚ} (hc : check p q r T c = true) {t : ℝ} (ht : t ≤ T) :
    2000000000 * gain p q r t ≤ (c:ℝ) := by
  simp only [check, decide_eq_true_eq] at hc
  obtain ⟨hr,hT,hq,hp,he|hs⟩ := hc
  · obtain ⟨he,hc⟩ := he
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have ht' : (0:ℝ) ≤ T := by exact_mod_cast hT
    have hq' : (r:ℝ)*T ≤ q := by exact_mod_cast hq
    have he' := (Rat.cast_le (K:=ℝ)).mpr he
    have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
    push_cast at he' hc'
    have hend := endpoint hr' ht' hq' he' ht
    exact (mul_le_mul_of_nonneg_left hend (by norm_num : (0:ℝ) ≤ 2000000000)).trans hc'
  · obtain ⟨hl,hv,hs⟩ := hs
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have ht' : (0:ℝ) ≤ T := by exact_mod_cast hT
    have hq' : (r:ℝ)*T ≤ q := by exact_mod_cast hq
    have hp' : (0:ℝ) ≤ p := by exact_mod_cast hp
    have hl' := (Rat.cast_le (K:=ℝ)).mpr hl
    have hv' := (Rat.cast_le (K:=ℝ)).mpr hv
    have hs' := (Rat.cast_le (K:=ℝ)).mpr hs
    push_cast at hl' hv' hs'
    exact stationary_ceiling hr' ht' hq' hp' hl' ht (by norm_num) hv' hs' (by linarith)

open Grid
def Prices (data : Rows) : Prop :=
  (∀ n : ℕ, n < 25 → ∀ j : ℕ, j < 865 → ∀ t : ℝ, t ≤ 23/50 →
    2000000000 * gain j (2078+57*(mark n:ℝ)) (1040+160*(mark n:ℝ)) t ≤
      2000 * (readAt data (39+n) j : ℝ)) ∧
  (∀ n : ℕ, 25 ≤ n → n < 38 → ∀ j : ℕ, j < 321 → ∀ t : ℝ, t ≤ 9/5 →
    let b := (readAt data (39+n) j:ℝ) - (j:ℝ)^2*12500
    let r := 1031-15*(mark n:ℝ)
    b ≤ 620000000 ∧ 2000000000 * gain (6*j) (240+3*r) r t ≤
      6000*((mark n:ℝ)*10000000-b))

theorem audit_sound {data : Rows} (h : audit data = true) : Prices data := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  constructor
  · intro n hn j hj t ht
    have e := bound (h.1 n hn j hj) (t:=t) (by push_cast; exact ht)
    push_cast at e
    exact e
  · intro n hn hn' j hj t ht
    obtain ⟨hb,he⟩ := h.2 (n-25) (by omega) j hj
    rw [Nat.add_sub_of_le hn] at hb he
    have e := bound he (t:=t) (by push_cast; exact ht)
    have hh := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at e hh
    exact ⟨hh,e⟩

theorem actual_cubics [Grid.Receipts] : Prices inputs := audit_sound Grid.Receipts.cubic_check
#print axioms audit_sound
#print axioms actual_cubics
end CubicBox
