import EOddsGroup
import EEndOutgoing

/-! Local analytic assumptions are separated from the interval
calculation and from the moment bounds on the truncated state law. -/
noncomputable section
namespace AppendixE.Odds.Arc.Local
open Real MeasureTheory Set AppendixD End.Ref Intv
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def capA (b : Params) (d L : ℝ) :=
  End.Heat.alpha d L ∈ Icc 0 (val b.a) ∧ End.Heat.beta d L ∈ Icc 0 (val b.β)

structure Shape (a : Local) (b : Params) : Prop where
  lo : Hit b.outer (a.t a.p)
  hi : Hit b.shared (a.t a.q)
  lo₀ : Hit b.outer 0
  hi₀ : Hit b.shared 0
  inner₀ : Hit b.I 0
  g₀ : Hit b.J 0

structure Inputs (a : Local) (b : Params) : Prop where
  caps : capA b a.d a.L
  first : Hit b.E a.e
  second : Hit b.J a.g
  third : Hit b.F a.f
  fourth : Hit b.H a.h
  K : Hit b.K₀ (a.K/a.σ)
  rate : Hit b.G₀ a.rate
  gamma : Hit b.Γ₀ (Price.rate a.L)

variable {a : Local} {p : Params}

theorem Regular.weight (h : a.Regular) (hi : Inputs a p) :
    RawChi (val p.a) (alpha a.z) (a.coeff.χ) a.ω := by
  have hw := (nominal_bounds h.site).1
  have hx := (nominal_bounds (by rw [abs_neg];exact h.site : |-a.z| ≤ 26)).1
  have hd : 0 < stiffness a.z := by linarith only [stiffness26 h.site]
  have hu : u a.z ≤ 0.00591 :=
    (scaled_u h.site).trans (mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ h.omega.1.le h.omega.2))
  have eta : Price.eta a.d ∈ Icc (0:ℝ) 0.88 := by
    unfold Price.eta
    exact ⟨by positivity,by nlinarith only [h.low,h.high,mul_nonneg (sub_nonneg.mpr h.low) (sub_nonneg.mpr h.high)]⟩
  refine ⟨⟨h.omega.1.le,h.omega.2⟩,hw.1,hw.2,?_,?_,?_⟩
  · rw [ω,End.Ref.k,div_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    unfold stiffness;linarith only [hx.1]
  · change _ ≤ χ _ _ _
    unfold χ;linarith only [hi.caps.1.1,mul_le_mul eta.2 hu h.u_nonneg (by norm_num)]
  change χ _ _ _ ≤ _
  unfold χ;linarith only [hi.caps.1.2,hw.1,mul_nonneg eta.1 h.u_nonneg]

theorem Regular.x (h : a.Regular) (hi : Inputs a p) : Hit p.X a.coeff.X := by
  have hh := (h.weight hi).first
  refine ⟨le_trans ?_ hh.1,hh.2.trans ?_⟩
  · change val (min 0 (Intv.D-5*p.a)) ≤ _
    refine le_min ((val_le (min_le_left _ _)).trans (by norm_num [val])) ?_
    apply (val_le (min_le_right _ _)).trans
    norm_num [val,Intv.D]
    linarith
  norm_num [val,Intv.D,Params.X]

theorem Regular.y (h : a.Regular) (hi : Inputs a p) : Hit p.Y a.coeff.Y := by
  have hh := (h.weight hi).second
  refine ⟨le_trans ?_ hh.1,hh.2.trans ?_⟩
  · change val (min 0 (Intv.D-(15*p.a+1)/2)) ≤ _
    refine le_min ((val_le (min_le_left _ _)).trans (by norm_num [val])) ?_
    apply (val_le (min_le_right _ _)).trans
    have h₀ : 15*p.a ≤ 2*((15*p.a+1)/2) := by omega
    have h₁ : (15:ℝ)*p.a ≤ 2*(((15*p.a+1)/2:ℤ):ℝ) := by exact_mod_cast h₀
    norm_num only [val,Intv.D,Int.cast_sub,Int.cast_ofNat]
    linarith only [h₁]
  norm_num [val,Intv.D,Params.Y]

theorem Regular.w (h : a.Regular) (hi : Inputs a p) : Hit p.W a.coeff.W := by
  have hh := (h.weight hi).third
  refine ⟨le_trans ?_ hh.1,hh.2.trans ?_⟩
  · have hp : Hit (R.point p.a) (val p.a) := ⟨le_rfl,le_rfl⟩
    have hw := hp.mul ((show Hit (R.c 1000000) 1 by odds_constant).sub
      ((show Hit (R.c 2500000) 2.5 by odds_constant).mul hp))
    exact le_min ((val_le (min_le_left _ _)).trans (by norm_num [val,Intv.D]))
      ((val_le (min_le_right _ _)).trans hw.1)
  norm_num [val,Intv.D,Params.W]

theorem Shape.state (h : Shape a p) {x : ℝ} (hx : x ∈ Icc a.p a.q) : Hit p.I (a.t x) := by
  exact ⟨h.lo.1.trans (by unfold t;linarith only [hx.1]),(show a.t x ≤ a.t a.q by
    unfold t;linarith only [hx.2]).trans h.hi.2⟩

#print axioms Regular.weight
end AppendixE.Odds.Arc.Local
