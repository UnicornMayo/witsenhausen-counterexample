import ESpaceBook

/-! Move the switch inequalities to conditional group means. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixB AppendixD Set
set_option maxHeartbeats 1800000

variable {S g : ℝ → ℝ} {m b p q r s t z w h k d : ℝ}

/-- All numerical conclusions for one edge. The band includes the
sharper upper bound used in the comparison of three switches. -/
structure Bounds (p q r z w : ℝ) : Prop where
  link : Link z q w
  lower : 5.80 < w-z
  upper : w-z < 8.26
  midpoint : |q-z-(w-z)/2| ≤ 0.60
  first : z-p ≤ 4.40
  last : 2.16 ≤ r-w
  outer : 10 ≤ z → 6.10+0.15*(min z 12-10) < w-z

theorem Bounds.next (hb : Bounds p q r z w) : 2.30 ≤ w-q := by
  linarith only [hb.lower,(abs_le.mp hb.midpoint).2]

theorem Bounds.test_band (hb : Bounds p q r z w) :
    5.8+0.6 * max z 0 * (z-10)/119 ≤ w-z := by
  rcases le_total z 10 with hz|hz
  · linarith only [hb.lower,mul_nonpos_of_nonneg_of_nonpos (le_max_right z 0)
      (sub_nonpos.mpr hz)]
  rw [max_eq_left (by linarith)]
  have ho := hb.outer hz
  rcases le_total z 12 with hh|hh
  · rw [min_eq_left hh] at ho
    linarith only [ho,hz,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hh)]
  rw [min_eq_right hh] at ho
  linarith only [ho,hz,mul_nonneg (sub_nonneg.mpr hb.link.mean.2.le)
    (show 0 ≤ z+7 by linarith)]

theorem shift_cap {a c x : ℝ} (ha : 0 ≤ a) (hf : Radii.fits 0.17 a c)
    (hc : k ≤ c) (he : a ≤ d-k) (hx : 0 ≤ x)
    (hu : x ≤ k) (ht : d ≤ h) (bound : 0.17+(h-x)^2/25 < 0.0384*x^2) :
    False := by
  have hc' : x ≤ c := hu.trans hc
  have ha' : a ≤ h-x := by linarith
  unfold Radii.fits at hf
  linarith only [hf,bound,pow_le_pow_left₀ ha ha' 2,pow_le_pow_left₀ hx hc' 2]

private theorem half {a c : ℝ} (ha : 0 ≤ a) (hf : Radii.fits 0.17 a c)
    (hc : k ≤ c) (he : a ≤ d-k) (hl : 5.80 ≤ d) (hu : d ≤ 8.50) :
    k < d/2+0.44 := by
  by_contra! hh
  apply shift_cap ha hf hc he (by linarith) hh le_rfl
  linarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem shifted_midpoint (ht : Tie g m b q s t)
    (hm : |z-m| < 0.160) (hb : |w-b| < 0.160)
    (hl : 5.80 ≤ w-z) (hu : w-z ≤ 8.50) :
    |q-z-(w-z)/2| ≤ 0.60 := by
  rw [abs_lt] at hm hb
  have ha := half (sub_nonneg.mpr ht.inside.1.le)
    (ht.fit_left ht.pair.left.low le_rfl).2 (k:=w-q-0.160) (by linarith) (by linarith) hl hu
  have hc := half (sub_nonneg.mpr ht.inside.2.le)
    (ht.fit_right ht.pair.right.low le_rfl).2 (k:=q-z-0.160) (by linarith) (by linarith) hl hu
  rw [abs_le]
  constructor <;> linarith

theorem first_radius (hj : Junction S g m b q) :
    (2.38 < q-m ∧ q-m < 4.19) ∧ (2.38 < b-q ∧ b-q < 4.19) := by
  obtain ⟨s,t,h,_⟩ := hj.limits
  exact h.distances

theorem initial (hs : Spaced g) (h : Interior S g m p q z)
    (hj : Junction S g m b q) (hl : Link z q w) (hb : 0 ≤ b)
    (hw : |w-b| < 0.160) (hp : m-p < 4.19) (hr : 2.16 ≤ r-w) :
    Bounds p q r z w := by
  have hm := abs_le.mp h.range
  have hz := abs_lt.mp h.shift
  obtain ⟨ha,hc⟩ := hs.gap hj.adjacent hm.2 hb
  have hd : 5.80 < w-z := by
    rcases le_total m 0 with hh|hh
    · linarith only [ha hh,hz.2,(abs_lt.mp hw).1]
    linarith only [hc,h.positive hh,(abs_lt.mp hw).1]
  obtain ⟨s,t,ht,_⟩ := hj.limits
  exact ⟨hl,hd,by linarith only [ht.located.span.2,(abs_lt.mp hw).2,hz.1],
    shifted_midpoint ht.toTie (lt_trans h.shift (by norm_num)) hw hd.le hl.spacing.2,
    by linarith,hr,fun hh => by linarith⟩

theorem exterior_cap (he : Exterior S g b q r w) :
    |w-b| < 0.160 ∧ 2.16 ≤ r-w :=
  ⟨abs_lt.mpr ⟨he.shift.1,by linarith [he.shift.2]⟩,by linarith [he.radii.2.1,he.shift.2]⟩

theorem appended (ha : Exterior S g m p q z) (hb : Exterior S g b q r w)
    (hc : Eligible g m b) (ht : Tie g m b q s t) (hl : Link z q w)
    (hd : 5.80 < w-z) (ho : 10 ≤ z → 6.10+0.15*(min z 12-10) < w-z) :
    Bounds p q r z w :=
  ⟨hl,hd,by linarith [hc.2.1,ha.shift.1,hb.shift.2],
    shifted_midpoint ht (exterior_cap ha).1 (exterior_cap hb).1 hd.le hl.spacing.2,
    by linarith [ha.radii.1.2,ha.shift.2],(exterior_cap hb).2,ho⟩

#print axioms shifted_midpoint
#print axioms initial
#print axioms appended
end AppendixE.Space
