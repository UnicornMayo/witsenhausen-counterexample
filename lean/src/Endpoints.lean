import Contact

/-!
Appendix D.1 and D.2. The only analytic inputs are the reduction of the
Gaussian risk to the polynomial P and the moment comparison with a
nonnegative differential test. All coefficient and endpoint checks use
real arithmetic. The two estimates from the secant of P avoid taking
derivatives of the moment polynomial.
-/

namespace Contact
noncomputable section
set_option maxHeartbeats 2000000

def pivot : ℝ := (59/100)^2

/-- Positive, negative and constant terms of the divided difference at pivot. -/
def pos (u : ℝ) := 
    (63234884638003735354109295944442976001893/5184000000000000000000000000000000000000000)*u^2 +
    (4648828422293517769063285246895425453/518400000000000000000000000000000000000)*u^3 +
    (9268504619439642762420402173/5184000000000000000000000000000)*u^5 +
    (689193527917/576000000000000000)*u^8
def neg (u : ℝ) :=
    (4392175858575108997232345540817394000537410467/51840000000000000000000000000000000000000000000)*u^1 +
    (649961613819730603544014580035787/51840000000000000000000000000000000)*u^4 +
    (142516106536470098398889/172800000000000000000000000)*u^6 +
    (272415551987962769/17280000000000000000000)*u^7 +
    (530443/57600000000000)*u^9 +
    (1/1920000000)*u^10
def slope (u : ℝ) := (-35471898523699954419365794827585348515870725835627/518400000000000000000000000000000000000000000000000) + pos u - neg u

theorem secant (u : ℝ) :
    P u = P pivot + (u-pivot) * slope u := by
  unfold P pivot slope pos neg
  ring

theorem slope_range {u : ℝ} (hl : 0 ≤ u) (hu : u ≤ 121/100) :
    -201/1000 < slope u ∧ slope u < -3/100 := by
  have hp : pos u ≤ pos (121/100) := by unfold pos; gcongr
  have hn : neg u ≤ neg (121/100) := by unfold neg; gcongr
  have hp0 : 0 ≤ pos u := by unfold pos; positivity
  have hn0 : 0 ≤ neg u := by unfold neg; positivity
  norm_num [pos] at hp
  norm_num [neg] at hn
  unfold pos at hp0
  unfold neg at hn0
  unfold slope pos neg
  constructor <;> linarith

theorem at_pivot : 5264/10000 < P pivot := by norm_num [P,pivot]

theorem endpoints {t : ℝ} (ht : 59/100 ≤ t) (hu : t ≤ 11/10) :
    3105/10000 < t*P (t^2) := by
  have h0 : 0 ≤ t := by linarith
  have s := slope_range (sq_nonneg t) (by nlinarith)
  have hh : 0 ≤ P pivot + t*(t+59/100)*slope (t^2) := by
    have hj := mul_le_mul_of_nonneg_left (le_of_lt s.1)
      (show 0 ≤ t*(t+59/100) by positivity)
    have hk : t*(t+59/100) ≤ (11/10)*(11/10+59/100) := by gcongr
    linarith [at_pivot]
  have hx : t*P (t^2) = (59/100)*P pivot +
      (t-59/100)*(P pivot + t*(t+59/100)*slope (t^2)) := by
    rw [secant (t^2)]
    unfold pivot
    ring
  rw [hx]
  linarith [mul_nonneg (sub_nonneg.mpr ht) hh, at_pivot]

theorem final_endpoint : (4226/10000:ℝ) < (11/10)*P ((11/10)^2) := by
  norm_num [P]

theorem displacement {t p : ℝ} (ht : 0 ≤ t) (hu : t ≤ 59/100) (hp : p ≤ 17/100) :
    5263/10000 + (365/100)*(17/100-p) <
    P (t^2) + (3+weight t)*(17/100-p) := by
  have le : t^2 ≤ pivot := pow_le_pow_left₀ ht hu _
  have s := slope_range (sq_nonneg t)
    (le_trans le (by norm_num [pivot]))
  refine add_lt_add_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hp))
  · rw [secant (t^2)]
    linarith [at_pivot, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le)
      (show slope (t^2) ≤ 0 by linarith)]
  · unfold weight
    unfold pivot at le
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-(59/100)^2/2)
      (show (1:ℝ)-(59/100)^2/2 ≤ 1-t^2/2 by linarith) 2
    linarith

/-- D.2. The tests are written with their first and second derivatives and
    integrals from zero. The implication for a risk uses integration of
    the Wronskian and the differential inequality for that risk. -/
def A (x : ℝ) := 1-x^2+4*x^4/25
def Ap (x : ℝ) := -2*x+16*x^3/25
def App (x : ℝ) := -2+48*x^2/25
def AI (x : ℝ) := x-x^3/3+4*x^5/125
def B (x : ℝ) := x-x^3/2+7*x^5/100
def Bp (x : ℝ) := 1-3*x^2/2+35*x^4/100
def Bpp (x : ℝ) := -3*x+7*x^3/5
def BI (x : ℝ) := x^2/2-x^4/8+7*x^6/600
def long (x : ℝ) :=
  A x * (33/125-2*x/25) -
  Ap x * (318/625+33*x/125-x^2/25) - 62/100*AI x
def short (R b m x : ℝ) :=
  17/100 + B x * (b-m*x) - Bp x * R - 1031/1000*BI x

theorem long_test {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 2/5) :
    84/100 < A x ∧ Ap x ≤ 0 ∧ App x + 2*A x ≤ 0 ∧
    17/100*(-Ap x) ≤ 62/100*AI x ∧ long x < 4224/10000 := by
  have x2 := pow_le_pow_left₀ hl hu 2
  constructor
  · unfold A
    have : x^2 ≤ 4/25 := by linarith
    nlinarith [sq_nonneg (x^2-4/25)]
  constructor
  · unfold Ap
    nlinarith [mul_le_mul_of_nonneg_right x2 hl]
  constructor
  · unfold App A
    nlinarith [mul_le_mul_of_nonneg_right x2 (sq_nonneg x)]
  constructor
  · unfold Ap AI
    nlinarith [mul_le_mul_of_nonneg_right x2 hl, pow_nonneg hl 3, pow_nonneg hl 5]
  let d (y : ℝ) := 4639163/11718750 + 229322/1171875*y -
    80053/468750*y^2 - 2024/15625*y^3 - 22/3125*y^4
  have ds : long x = long (2/5) + (x-2/5)*d x := by
    unfold d long A Ap AI
    ring
  have dx : 0 ≤ d x := by
    unfold d
    linarith [pow_le_pow_left₀ hl hu 3, pow_le_pow_left₀ hl hu 4]
  have c : long (2/5) < 4224/10000 := by norm_num [long,A,Ap,AI]
  rw [ds]
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) dx]

theorem short_test {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 59/100) :
    0 ≤ B x ∧ 1/2 < Bp x ∧ Bpp x + 3*B x ≤ 0 := by
  have x2 := pow_le_pow_left₀ hl hu 2
  constructor
  · unfold B
    nlinarith [mul_le_mul_of_nonneg_right x2 hl, pow_nonneg hl 5]
  constructor
  · unfold Bp
    nlinarith [sq_nonneg (x^2-7/20)]
  · unfold Bpp B
    nlinarith [mul_le_mul_of_nonneg_right x2 (pow_nonneg hl 3), pow_nonneg hl 3]

theorem risk_300 {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 59/100) :
    short (300/1000) (352/1000) (80/1000) x < -3/10000 := by
  let d (y : ℝ) := (1318400453941877/6000000000000)*y^0 +
      (-13450839763697/60000000000)*y^1 +
      (-80014233283/600000000)*y^2 +
      (433657063/6000000)*y^3 +
      (854357/60000)*y^4 +
      (-10577/600)*y^5
  have ds : short (300/1000) (352/1000) (80/1000) x = short (300/1000) (352/1000) (80/1000) (59/100) +
      (x-59/100)*d x /1000 := by
    unfold d short B Bp BI
    ring
  have dx : 0 ≤ d x := by
    unfold d
    linarith [pow_le_pow_left₀ hl hu 2, pow_le_pow_left₀ hl hu 5,
      pow_nonneg hl 3, pow_nonneg hl 4]
  have c : short (300/1000) (352/1000) (80/1000) (59/100) < -3/10000 := by
    norm_num [short,B,Bp,BI]
  rw [ds]
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) dx]

theorem risk_270 {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 59/100) :
    short (270/1000) (296/1000) (40/1000) x < -3/10000 := by
  let d (y : ℝ) := (1009825720456997/6000000000000)*y^0 +
      (-12986004738017/60000000000)*y^1 +
      (-67050927763/600000000)*y^2 +
      (368628343/6000000)*y^3 +
      (718277/60000)*y^4 +
      (-8897/600)*y^5
  have ds : short (270/1000) (296/1000) (40/1000) x = short (270/1000) (296/1000) (40/1000) (59/100) +
      (x-59/100)*d x /1000 := by
    unfold d short B Bp BI
    ring
  have dx : 0 ≤ d x := by
    unfold d
    linarith [pow_le_pow_left₀ hl hu 2, pow_le_pow_left₀ hl hu 5,
      pow_nonneg hl 3, pow_nonneg hl 4]
  have c : short (270/1000) (296/1000) (40/1000) (59/100) < -3/10000 := by
    norm_num [short,B,Bp,BI]
  rw [ds]
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) dx]

end
end Contact
