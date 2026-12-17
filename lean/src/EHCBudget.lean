import EHCReserve
import EHCTrack

/-! The heat error is computed from the actual last two coefficient
models. A failed size guard or coefficient produces no result. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Loop Series.Numeric Series.Numeric.Balanced
set_option maxHeartbeats 880000
set_option maxRecDepth 10000

def Format.hBudget (F : Format) (a b : Model) (k : ℕ) : Option ℤ := do
  let p ← F.hTerm 6 a b 76
  let q ← F.hTerm 6 a b 75
  if F.check a (5*F.D/8) && F.check b (F.D/2) then
    let M := max 0 (max (F.full p) (F.full q))
    some (-((-(Temp.factor k*M))/1000000))
  else none

def Format.hGate (F : Format) (a b : Model) (e : Arg) (T : List R) (k : ℕ) : Model := do
  let err ← F.hBudget a b k
  F.hVal 6 a b e T k err

variable {F : Format} {a b : Model} {x y d L : ℝ} {k : ℕ} {M : ℤ} {e : Arg} {T : List R}

theorem Format.hAB (F : Format) (x y : ℝ) (ha : F.check a (5*F.D/8)) (hb : F.check b (F.D/2)) :
    Bounded (F.Valid x y) a (5/8) ∧ Bounded (F.Valid x y) b (1/2) := by
  have hd : (0:ℝ) < F.D := by exact_mod_cast F.dpos
  constructor
  · intro s hs
    apply (hs.bound ha).trans
    rw [div_le_iff₀ hd,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<8)]
    exact_mod_cast Int.ediv_mul_le (5*F.D) (by decide : (8:ℤ) ≠ 0)
  intro t ht
  apply (ht.bound hb).trans
  rw [div_le_iff₀ hd,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
  exact_mod_cast Int.ediv_mul_le F.D (by decide : (2:ℤ) ≠ 0)

theorem Format.hLast {p : Ball} (hp : a = some p) (hm : F.full p ≤ M) (x y : ℝ) (n : ℕ) :
    Bounded (F.Valid x y) a ((6:ℝ)^n*((((M:ℚ)/F.D)/6^n:ℚ):ℝ)) := by
  intro t ht
  have hc : F.check a M := by rw [hp];exact decide_eq_true hm
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]
  exact ht.bound hc

theorem Format.hTail (F : Format) (hk : k < 6) (hm : 0 ≤ M) :
    (Temp.caps ((M:ℚ)/F.D)).Heat 76 k (3/40)
      (((-((-(Temp.factor k*M))/1000000):ℤ):ℚ)/F.D) := by
  have hd : (0:ℚ)<F.D := by exact_mod_cast F.dpos
  apply Temp.scaled hk (by positivity)
  rw [←mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [div_le_iff₀' (by norm_num : (0:ℚ)<1000000)]
  exact_mod_cast ceil_le 1000000 (Temp.factor k*M) (by decide)

attribute [local irreducible] Format.hTerm Format.Valid Format.hVal

theorem Format.hCert (F : Format) (x y : ℝ) (hk : k < 6) {r : ℤ}
    (hr : F.hBudget a b k = some r) :
    ∃ c : Caps, Limits 6 c (F.Valid x y) a b (F.hTerm 6 a b) ∧
      c.Heat 76 k (3/40) ((r:ℚ)/F.D) := by
  unfold hBudget at hr
  cases hp : F.hTerm 6 a b 76 with
  | none => simp [hp] at hr
  | some p =>
    cases hq : F.hTerm 6 a b 75 with
    | none => simp [hp,hq] at hr
    | some q =>
      simp only [hp,hq,Option.bind_eq_bind,Option.bind] at hr
      split at hr
      next h =>
        have hr' := Option.some.inj hr
        subst r
        let m := max 0 (max (F.full p) (F.full q))
        have hm : 0 ≤ m := le_max_left _ _
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp h
        obtain ⟨ha,hb⟩ := F.hAB x y h₁ h₂
        refine ⟨Temp.caps ((m:ℚ)/F.D),?_,F.hTail hk hm⟩
        unfold Limits Temp.caps
        simp only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Nat.cast_ofNat]
        refine ⟨ha,hb,?_,?_⟩
        · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using
            Format.hLast hp ((le_max_left (F.full p) (F.full q)).trans (le_max_right 0 _)) x y 76
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using
            Format.hLast hq ((le_max_right (F.full p) (F.full q)).trans (le_max_right 0 _)) x y 75
      contradiction

theorem Format.Valid.hGate (h : e.Verified T) (hD : 1 ≤ Series.Numeric.val e.d)
    (hk : k < 6) (hd : 0 < d)
    (ha : F.Valid x y a ((Series.Numeric.val e.l-L)/Series.Numeric.val e.d))
    (hb : F.Valid x y b ((d/Series.Numeric.val e.d)^2-1)) :
    F.Valid x y (F.hGate a b e T k) (Series.heat d L k) := by
  unfold Format.hGate
  cases hr : F.hBudget a b k with
  | none => exact fail
  | some r =>
    obtain ⟨_,hl,he⟩ := F.hCert x y hk hr
    exact hVal h hD hk hd ha hb hl he

#print axioms Format.Valid.hGate
end AppendixE.Lane
