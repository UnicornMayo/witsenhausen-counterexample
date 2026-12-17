import EFitBounds
import EFitNeighbor
import EFitPoincare
import EFitFixed
import EAccounts

/-! An actual side is oriented from its own group to its neighbor.
An absent side uses the manuscript's exterior price and square. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

def eta (d : ℝ) := 0.74+0.05*(d-6.59)^2
theorem eta_pos (d : ℝ) : 0 ≤ eta d := by unfold eta;positivity

theorem eta_bound (P : Pair) : 1.234+0.15*h P.d-0.494 ≤ eta P.d := by
  unfold h eta
  rcases _root_.le_total P.d 7.34 with hp|hp
  · rw [max_eq_left (sub_nonpos.mpr hp)]; linarith [sq_nonneg (P.d-6.59)]
  rw [max_eq_right (sub_nonneg.mpr hp)]
  linarith only [sq_nonneg (P.d-8.09)]

inductive Slot
  | edge (P : Pair) (b : ℝ) (h : P.Conditions b)
  | absent

namespace Slot

def active : Slot → Bool
  | edge .. => true
  | absent => false

def price (s : Slot) (o a : ℝ) : Fixed.Side :=
  match s with
  | edge P _ h => ⟨P.c₀,P.c₂,a,o*P.c₃,P.beta4,eta P.d,0.4,
      (Pair.uniform h).1.1.1,eta_pos _,by norm_num⟩
  | absent => ⟨0,0,a,0,0,0.50,0.25,le_rfl,by norm_num,by norm_num⟩

def riskMean (M : Law) : Slot → ℝ
  | edge P .. => P.priceMean M
  | absent => 0

def gross (M : Law) : Slot → ℝ
  | edge P .. => P.fee M (eta P.d)
  | absent => M.ν/2-0.50*M.ν^2

def quartic : Slot → ℝ
  | edge P .. => (1+exp (-P.L))/800
  | absent => 0

def correction : Slot → ℝ
  | edge P .. => if P.d ≤ 6.4 then 0.0135*(1+exp (-P.L)) else 0
  | absent => 0

def localSide (s : Slot) (o a : ℝ) : AppendixE.Side :=
  ⟨s.active,(s.price o a).a-a,(s.price o a).b,(s.price o a).η⟩

def quoted (s : Slot) (o a u w : ℝ) :=
  (s.price o a).pred u w+2*((s.price o a).b4-s.quartic)*w^4

variable (s : Slot) (o a u : ℝ)

theorem nominal : (s.price o a).model = a := by cases s <;> rfl
theorem ell : (s.localSide o a).ell = (s.price o a).ℓ := by cases s <;> norm_num [localSide,active,AppendixE.Side.ell,price]
theorem T (w : ℝ) : (s.localSide o a).T u w = (s.price o a).T u w := by
  unfold AppendixE.Side.T localSide Fixed.Side.T Fixed.Side.χ
  dsimp only
  rw [s.nominal]

theorem cpos : 0 ≤ s.correction := by
  cases s with
  | absent => exact le_rfl
  | edge P b h => unfold correction;split <;> positivity

theorem allowance : 2*((s.price o a).b4-s.quartic) ≤ s.correction := by
  cases s with
  | absent => norm_num [price,quartic,correction]
  | edge P b h =>
    have hb := (Pair.uniform h).2.2.2
    simp only [price,quartic,correction]
    split
    · rcases h with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> linarith [exp_pos (-P.L)]
    rcases h with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> linarith

theorem setup (ho : |o| = 1) (hu : u ≤ 0.00591) :
    (s.price o a).ok u 0.0107 0.375 0.278 := by
  cases s with
  | absent => simp only [price,Fixed.Side.ok,abs_zero]; linarith
  | edge P b h =>
    have hd : P.d ≤ 8.26 := by rcases h with ⟨hh,_,_⟩|⟨_,hh,_,_⟩ <;> linarith
    have hp := P.lo
    have he : eta P.d ≤ 0.88 := by
      unfold eta
      nlinarith only [hp,hd,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hd)]
    have hh := Pair.uniform h
    simp only [price,Fixed.Side.ok,abs_mul,ho,one_mul]
    linarith only [mul_le_mul_of_nonneg_left hu (eta_pos P.d),he,hh.1.1.1,
      hh.2.2.1,abs_nonneg P.c₃]

theorem gross_eq (M : Law) :
    s.gross M = M.ν/2 + s.riskMean M - (s.price o a).η*M.ν^2 := by
  cases s <;> simp [gross,riskMean,Pair.fee,price]

theorem charge (Y : ℝ → ℝ) (μ : Measure ℝ) (M : Law)
    (he : M.μ = μ.map (fun x => o*Y x)) (hm : Measurable Y) (ho : |o| = 1) :
    (∫ x, (s.price o a).poly (Y x) ∂μ) ≤ s.riskMean M := by
  cases s with
  | absent => simp [Fixed.Side.poly,price,riskMean]
  | edge P b h =>
    let f (t : ℝ) := P.c₀+P.c₂*t^2+P.c₃*t^3-P.beta4*t^4
    have hf : Continuous f := by unfold f;fun_prop
    have ht : Integrable (fun t => P.c₁*t) M.μ := M.int (by fun_prop)
    have hj := integral_mono_ae ((M.int hf).add ht) (P.single_mean M).1 (by
      filter_upwards [M.support] with t ht'
      simp only [Pi.add_apply,f]
      linarith only [Pair.price_lower h (ht'.trans (by norm_num))])
    simp only [Pi.add_apply] at hj
    rw [integral_add (M.int hf) ht,integral_const_mul,M.zero,mul_zero,add_zero,he,
      integral_map (by fun_prop) hf.aestronglyMeasurable] at hj
    rw [←he] at hj
    refine le_trans (le_of_eq ?_) hj
    have ho₂ : o^2=1 := by rw [←sq_abs,ho,one_pow]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [price,Fixed.Side.poly,f,mul_pow,show o^4=1 by rw [show (4:ℕ)=2+2 by decide,pow_add,ho₂,one_mul],
        show o^3=o by rw [show (3:ℕ)=2+1 by decide,pow_add,ho₂,one_mul,pow_one],ho₂]
      ring)

#print axioms setup
#print axioms charge
end Slot
end AppendixE.Fit
