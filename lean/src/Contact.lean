import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/-!
Algebraic part of the contact inequality in Appendix D.

The variables are real. This file checks the finite moment recurrence,
the three expectations after expanding the square, and the resulting
polynomial identity. The secant and polynomial barrier checks are in Endpoints. The analytic changes of measure,
differentiability and Gaussian integration by parts are separate.
-/

namespace Contact
noncomputable section

set_option maxHeartbeats 4000000

/-- Shifted Gaussian moments only through the last order used. -/
def raw (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1*s^1
  | 2 => 1*s^2 + 1
  | 3 => 1*s^3 + 3*s^1
  | 4 => 1*s^4 + 6*s^2 + 3
  | 5 => 1*s^5 + 10*s^3 + 15*s^1
  | 6 => 1*s^6 + 15*s^4 + 45*s^2 + 15
  | 7 => 1*s^7 + 21*s^5 + 105*s^3 + 105*s^1
  | 8 => 1*s^8 + 28*s^6 + 210*s^4 + 420*s^2 + 105
  | 9 => 1*s^9 + 36*s^7 + 378*s^5 + 1260*s^3 + 945*s^1
  | 10 => 1*s^10 + 45*s^8 + 630*s^6 + 3150*s^4 + 4725*s^2 + 945
  | 11 => 1*s^11 + 55*s^9 + 990*s^7 + 6930*s^5 + 17325*s^3 + 10395*s^1
  | 12 => 1*s^12 + 66*s^10 + 1485*s^8 + 13860*s^6 + 51975*s^4 + 62370*s^2 + 10395
  | 13 => 1*s^13 + 78*s^11 + 2145*s^9 + 25740*s^7 + 135135*s^5 + 270270*s^3 + 135135*s^1
  | 14 => 1*s^14 + 91*s^12 + 3003*s^10 + 45045*s^8 + 315315*s^6 + 945945*s^4 + 945945*s^2 + 135135
  | 15 => 1*s^15 + 105*s^13 + 4095*s^11 + 75075*s^9 + 675675*s^7 + 2837835*s^5 + 4729725*s^3 + 2027025*s^1
  | 16 => 1*s^16 + 120*s^14 + 5460*s^12 + 120120*s^10 + 1351350*s^8 + 7567560*s^6 + 18918900*s^4 + 16216200*s^2 + 2027025
  | _ => 0

theorem raw_spec (s : ℝ) :
    raw s 0 = 1 ∧ raw s 1 = s ∧
    ∀ n : ℕ, n ≤ 14 → raw s (n+2) = s * raw s (n+1) + (n+1 : ℝ) * raw s n := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [raw]
  · intro n hn
    interval_cases n <;> norm_num [raw] <;> ring

def weight (t : ℝ) := (1-t^2/2)^2

/-- The test q, represented by the action of multiplying a moment sequence by q. -/
def timesQ (t : ℝ) (m : ℕ → ℝ) (i : ℕ) :=
  (53*t/100)*m i + ((54+14*t^2)/100)*m (i+1)
  - m (i+3)/12 + m (i+5)/200 - m (i+7)/10000

def first (t s : ℝ) := timesQ t (raw s)
def second (t s : ℝ) := timesQ t (first t s)

/-- Mean of R at shift t, where R = (1+t x-x q)^2/(12/5). -/
def R (t : ℝ) : ℝ :=
  5/12 * (1 + 2*t*(raw t 1) + t^2*(raw t 2) - 2*first t t 1 -
    2*t*first t t 2 + second t t 2)

/-- Mean of J at shift zero. -/
def J (t : ℝ) : ℝ :=
  let b := weight t
  let f := first t 0
  let y := second t 0
  t*(2*f 0 + 2*t*f 1 - y 1) + 5/6 *
    (-b - 3*t*f 0 + (2*b - 3*t^2)*f 1 + b*t*f 2 + 3*t*y 1 - b*y 2)

/-- Mean of L at shift -t. -/
def L (t : ℝ) : ℝ :=
  let b := weight t
  let f := first t (-t)
  let y := second t (-t)
  t*(-2*b*f 0 - 3*t*y 0 + b*y 1) +
    5/12 * (b^2 + 2*b*(3*t*f 0 - b*f 1) + 9*t^2*y 0 - 6*t*b*y 1 + b^2*y 2)

def taylor (u : ℝ) := 1+u+u^2/2+u^3/6+u^4/16

theorem reduceR (t : ℝ) : R t =
    (6488003/28800000) +
    (474011/7200000)*(t^2)^1 +
    (-435773/7200000)*(t^2)^2 +
    (190367/108000000)*(t^2)^3 +
    (61339/8640000)*(t^2)^4 +
    (3613/36000000)*(t^2)^5 +
    (-341/36000000)*(t^2)^6 +
    (1/12000000)*(t^2)^7 +
    (1/240000000)*(t^2)^8 := by
  norm_num [R, weight, second, first, timesQ, raw]
  ring

theorem reduceJ (t : ℝ) : J t =
    (-6488003/14400000) +
    (2379151/2880000)*(t^2)^1 +
    (-15158723/57600000)*(t^2)^2 +
    (211/1875)*(t^2)^3 +
    (-49/4000)*(t^2)^4 := by
  norm_num [J, weight, second, first, timesQ, raw]
  ring

theorem reduceL (t : ℝ) : L t =
    (6488003/28800000) +
    (-250169051/720000000)*(t^2)^1 +
    (56664839/160000000)*(t^2)^2 +
    (-167970107/2160000000)*(t^2)^3 +
    (-16549351/34560000000)*(t^2)^4 +
    (-26681221/1728000000)*(t^2)^5 +
    (561970907/43200000000)*(t^2)^6 +
    (-147277211/43200000000)*(t^2)^7 +
    (31403479/86400000000)*(t^2)^8 +
    (164759/14400000000)*(t^2)^9 +
    (-8981/14400000000)*(t^2)^10 +
    (1/320000000)*(t^2)^11 +
    (1/3840000000)*(t^2)^12 := by
  norm_num [L, weight, second, first, timesQ, raw]
  ring

/-- The lower polynomial from the shifted Gaussian test. -/
def P (u : ℝ) : ℝ :=
    (22010007/40000000)*u^0 +
    (-6229239/160000000)*u^1 +
    (-14235483/160000000)*u^2 +
    (156841043/17280000000)*u^3 +
    (959909/72000000)*u^4 +
    (-426390799/32400000000)*u^5 +
    (33615001/16200000000)*u^6 +
    (-11797319/14400000000)*u^7 +
    (-87379/5400000000)*u^8 +
    (4319/3600000000)*u^9 +
    (-13/1440000000)*u^10 +
    (-1/1920000000)*u^11
theorem identity (t : ℝ) :
    t^2*(2 - 17/100*(3+weight t)) - (J t + L t + taylor (t^2)*R t) =
      t^2 * P (t^2) := by
  rw [reduceJ, reduceL, reduceR]
  unfold weight taylor P
  ring

end
end Contact
