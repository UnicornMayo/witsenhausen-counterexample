import CubicNat
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend

namespace CubicKernel

/-! The switch and the endpoint test are the same inequalities with
positive denominators cleared. -/

private theorem switch_eq {r b : ℕ} (q a : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hq : r*a ≤ q*b) :
    min ((a:ℚ)/b) (((q:ℚ)-r*((a:ℚ)/b))/(2*r)) =
      ((min (2*r*a) (q*b-r*a) : ℕ) : ℚ) / ((2*r*b : ℕ) : ℚ) := by
  have hr' : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hb' : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : 0 < 2*(r:ℚ)*b := mul_pos (mul_pos (by norm_num) hr') hb'
  rw [Nat.cast_min, Nat.cast_sub hq]
  push_cast
  rw [← min_div_div_right he.le]
  congr 1 <;> field_simp

private theorem switch_le {p q r d e : ℕ} (he : 0 < e)
    (h : 2*q*d*e ≤ p*e^2 + 3*r*d^2) :
    (d:ℚ)/e * (2*q - 3*r*((d:ℚ)/e)) ≤ p := by
  have he' : (0:ℚ) < e := by exact_mod_cast he
  have hh : 2*(q:ℚ)*d*e ≤ (p:ℚ)*e^2 + 3*r*d^2 := by exact_mod_cast h
  field_simp
  linarith only [hh]

private theorem le_switch {p q r d e : ℕ} (he : 0 < e)
    (h : p*e^2 + 3*r*d^2 ≤ 2*q*d*e) :
    (p:ℚ) ≤ (d:ℚ)/e * (2*q - 3*r*((d:ℚ)/e)) := by
  have he' : (0:ℚ) < e := by exact_mod_cast he
  have hh : (p:ℚ)*e^2 + 3*r*d^2 ≤ 2*(q:ℚ)*d*e := by exact_mod_cast h
  field_simp
  linarith only [hh]

private theorem endpoint_le {p q r a b c : ℕ} (hb : 1 ≤ b)
    (h : 2000000000*(p*a*b^2+r*a^3) ≤ c*b^3+2000000000*q*a^2*b) :
    2000000000*((p:ℚ)*(a/b)-q*(a/b)^2+r*(a/b)^3) ≤ c := by
  have hb' : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hh : 2000000000*((p:ℚ)*a*b^2+r*a^3) ≤ c*b^3+2000000000*q*a^2*(b:ℚ) :=
    by exact_mod_cast h
  field_simp
  linarith only [hh]

private theorem stationary_le {p q r c : ℕ}
    (hd : 3*r*p ≤ q^2)
    (hv : 2000000000*q^3 ≤ c*(27*r^2)+2000000000*3*q*(q^2-3*r*p))
    (hs : 4*2000000000^2*(q^2-3*r*p)^3 ≤
      (c*(27*r^2)+2000000000*3*q*(q^2-3*r*p) - 2000000000*q^3)^2) :
    let D := (q:ℚ)^2 - 3*r*p
    let v := (c:ℚ)*(27*r^2) - 2000000000*((q:ℚ)^3-3*q*D)
    0 ≤ v ∧ 4*2000000000^2*D^3 ≤ v^2 := by
  dsimp only
  have hD : ((q^2-3*r*p : ℕ) : ℚ) = (q:ℚ)^2 - 3*r*p := by rw [Nat.cast_sub hd]; push_cast; rfl
  have hV :
      ((c*(27*r^2)+2000000000*3*q*(q^2-3*r*p) - 2000000000*q^3 : ℕ) : ℚ) =
        (c:ℚ)*(27*r^2) - 2000000000*((q:ℚ)^3-3*q*((q:ℚ)^2 - 3*r*p)) := by
    rw [Nat.cast_sub hv]
    push_cast
    rw [hD]
    linarith only
  rw [← hV, ← hD]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hs⟩

/-- Natural-number acceptance implies the original rational certificate.
The reverse direction is not needed. -/
theorem test_ok {p q r a b c : ℕ} (h : test p q r a b c = true) :
    CubicBox.check p q r (a/b) c = true := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hr, hb⟩, hq⟩, hh⟩ := h
  have hr' : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hb' : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : 0 < 2*r*b := Nat.mul_pos (Nat.mul_pos (by decide) hr) hb
  have hq' : (r:ℚ)*(a/b) ≤ q := by
    rw [← mul_div_assoc, div_le_iff₀ hb']
    exact_mod_cast hq
  simp only [CubicBox.check, decide_eq_true_eq]
  refine ⟨hr', div_nonneg (Nat.cast_nonneg _) hb'.le, hq', Nat.cast_nonneg _, ?_⟩
  rw [switch_eq q a hr hb hq]
  rcases hh with ⟨h₁,h₂⟩|⟨⟨⟨h₁,hd⟩,hv⟩,hs⟩
  · exact Or.inl ⟨switch_le he h₁, endpoint_le hb h₂⟩
  · exact Or.inr ⟨le_switch he h₁, stationary_le hd hv hs⟩

theorem first_ok {n j w : ℕ} (hn : n < 25) (h : first n j w = true) :
    let m := (Grid.mark n : ℚ)
    CubicBox.check j (2078+57*m) (1040+160*m) (23/50) (2000*(w:ℚ)) = true := by
  unfold first at h
  have hh := test_ok h
  simp only [Grid.mark, ite_eq_left hn, Int.cast_natCast]
  push_cast at hh
  exact hh

private theorem risk_eq (s : ℕ) : (Grid.mark (25+s) : ℚ) = (risk s:ℚ) := by
  have he : Grid.mark (25+s) = (risk s:ℤ) := by
    unfold Grid.mark risk
    split_ifs <;> omega
  rw [he, Int.cast_natCast]

theorem second_ok {s j w : ℕ} (h : second s j w = true) :
    let m := (Grid.mark (25+s) : ℚ)
    let r := 1031-15*m
    let z := (w:ℚ)-j^2*12500
    z ≤ 620000000 ∧
      CubicBox.check (6*j) (240+3*r) r (9/5) (6000*(m*10000000-z)) = true := by
  simp only [second, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hr,hb⟩, hw⟩, hh⟩ := h
  have h₁ := test_ok hh
  dsimp only
  rw [risk_eq]
  refine ⟨?_, ?_⟩
  · have hb' : (w:ℚ) ≤ (j:ℚ)^2 * 12500 + 620000000 := by exact_mod_cast hb
    linarith only [hb']
  · push_cast at h₁
    rw [Nat.cast_sub hr, Nat.cast_sub hw] at h₁
    push_cast at h₁
    rw [show (risk s:ℚ)*10000000-((w:ℚ)-j^2*12500) =
      (risk s:ℚ)*10000000+j^2*12500-w by linarith only]
    exact h₁

theorem audit_of_scan (rows : Grid.Rows) (get : ℕ → ℕ → ℕ)
    (read : ∀ i j, Grid.readAt rows i j = (get i j:ℤ))
    (h₁ : scan (typeOne get) 25 = true) (h₂ : scan (typeTwo get) 13 = true) :
    CubicBox.audit rows = true := by
  simp only [CubicBox.audit, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    read, Int.cast_natCast]
  constructor
  · intro n hn j hj
    exact first_ok hn (scan_ok (scan_ok h₁ n hn) j hj)
  · intro s hs j hj
    exact second_ok (scan_ok (scan_ok h₂ s hs) j hj)

#print axioms audit_of_scan

end CubicKernel

