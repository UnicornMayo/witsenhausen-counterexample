import ELaneSeries

/-! A uniform guard for the n=70 moment calculation. If the two
input norms are at most 20 and 2, the error allowance is no larger
than the greater of the last two coefficient norms. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Loop Series Series.Thermal
set_option maxHeartbeats 2500000

def Format.close (F : Format) (a b p q v : Model) (k : ℕ) : Model := do
  let c ← p
  let d ← q
  if F.check a (20*F.D) && F.check b (2*F.D) then
    Format.extend v (-((-(max (F.full c) (F.full d))) / (71+k:ℤ)))
  else none

def Format.integral (F : Format) (a b : Model) (k : ℕ) :=
  F.close a b (F.term a b 69) (F.term a b 68) (F.sum a b k 70) k

variable {F : Format} {x y s t : ℝ} {a b p q v : Model} {k : ℕ}

theorem cheap_tail {c : ℕ → ℝ} {E : ℝ} (ha : |s| ≤ 20) (hb : |t| ≤ 2)
    (hp : |c 69| ≤ E) (hq : |c 68| ≤ E) : Allow s t c 69 E := by
  have hn := (abs_nonneg _).trans hp
  rw [Allow,show prev c 69 = c 68 from rfl]
  push_cast
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ |s|+|t|))
    (mul_le_mul_of_nonneg_left hq (abs_nonneg t))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right ha hn,mul_le_mul_of_nonneg_right hb hn,hn]

theorem Format.closed (ha : F.Valid x y a s) (hb : F.Valid x y b t)
    (hp : F.Valid x y p (P s t 69)) (hq : F.Valid x y q (P s t 68))
    (hv : F.Valid x y v (Series.value (P s t) 69 k)) :
    F.Valid x y (F.close a b p q v k) (∫ u in (0:ℝ)..1, expo s t u*u^k) := by
  cases p with
  | none => exact Format.Valid.fail
  | some c =>
    cases q with
    | none => exact Format.Valid.fail
    | some d =>
      simp only [Format.close,Option.bind_eq_bind,Option.bind]
      split
      next h =>
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp h
        have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
        have hx : |s| ≤ 20 := by simpa [hd.ne'] using ha.bound h₁
        have hy : |t| ≤ 2 := by simpa [hd.ne'] using hb.bound h₂
        let E := max (F.full c) (F.full d)
        have hl : |P s t 69| ≤ (E:ℝ)/F.D :=
          (le_div_iff₀ hd).mpr ((Format.Valid.some.mp hp).real_bound.trans
            (Int.cast_le.mpr (le_max_left _ _)))
        have hr : |P s t 68| ≤ (E:ℝ)/F.D :=
          (le_div_iff₀ hd).mpr ((Format.Valid.some.mp hq).real_bound.trans
            (Int.cast_le.mpr (le_max_right _ _)))
        have hh := eval_bound (recurrence s t 69) ((abs_nonneg _).trans hl)
          (cheap_tail hx hy hl hr) k
        apply hv.extend
        refine (mul_le_mul_of_nonneg_right hh hd.le).trans ?_
        have he : 0 < (71:ℤ)+k := by positivity
        let j := -((-E)/(71+k:ℤ))
        have hc : (E:ℝ) ≤ ((71:ℤ)+k:ℤ)*(j:ℝ) := by exact_mod_cast ceil_le _ E he
        rw [show (E:ℝ)/F.D/((69:ℕ)+ (k:ℝ)+2)*F.D = E/((71:ℤ)+k:ℤ) by
          push_cast; field_simp;ring]
        exact (div_le_iff₀' (by exact_mod_cast he : (0:ℝ) < ((71:ℤ)+k:ℤ))).mpr hc
      exact Format.Valid.fail

theorem Format.Valid.integral (ha : F.Valid x y a s) (hb : F.Valid x y b t) (k : ℕ) :
    F.Valid x y (F.integral a b k) (∫ u in (0:ℝ)..1, expo s t u*u^k) := by
  have hr := F.trace x y a b 69
  exact Format.closed ha hb (hr.eval ha hb 69 le_rfl) (hr.eval ha hb 68 (by decide))
    (Format.partial_sum ha hb k 69)

#print axioms Format.Valid.integral
end AppendixE.Lane
