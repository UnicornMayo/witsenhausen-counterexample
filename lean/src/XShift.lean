import ASite
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Choosing the first inward comparison site with a continuous shift.
Monotonicity of the shift is not required. The curvature hypothesis is
used only in the strict sublevel set, before the first threshold crossing. -/
noncomputable section
namespace WitsExt.Site
open Set
set_option maxHeartbeats 1500000

variable {e d τ : ℝ → ℝ} {m P κ a B : ℝ}

/-- On the positive ray choose the largest root on the safe interval.
The shifted derivative need not be monotone and may have other roots. -/
theorem shift_right
    (he : ∀ x, HasDerivAt e (d x) x) (hd : Continuous d)
    (hdm : d m = 0) (hm : 0 ≤ m) (hp : e m < P)
    (hk : 0 < κ) (ha : 0 ≤ a)
    (hcurv : ∀ x ∈ Icc 0 m, e x < P → ∃ b, HasDerivAt d b x ∧ κ ≤ b)
    (hτ : Continuous τ) (hτm : 0 ≤ τ m) (hτ0 : τ 0 = 0)
    (hB : ∀ x ∈ Icc 0 m, |τ x| ≤ B)
    (hsharp : 4*a^2*B^2 < 2*κ*(P-e m)) :
    ∃ z ∈ Icc 0 m, d z = -(2*a)*τ z ∧ |m-z| ≤ 2*a*|τ z|/κ ∧
      (∀ x ∈ Icc z m, e x < P ∧ κ*|m-x| ≤ |d x| ∧
        2*κ*(e x-e m) ≤ (d x)^2) ∧
      ∀ x ∈ Icc z m, d x = -(2*a)*τ x → x = z := by
  have ec : Continuous e := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  obtain ⟨w,hw,hw0,hcap,hi⟩ := AppendixA.first_level ec hm hp
  have cv (x : ℝ) (hx : x ∈ interior (Icc w m)) :
      HasDerivAt d (deriv d x) x ∧ κ ≤ deriv d x := by
    rw [interior_Icc] at hx
    obtain ⟨b,hb,hk'⟩ := hcurv x ⟨hw.1.trans hx.1.le,hx.2.le⟩ (hi x ⟨hx.1,hx.2.le⟩)
    rw [hb.deriv]
    exact ⟨hb,hk'⟩
  have hs : MonotoneOn (fun x => d x-κ*x) (Icc w m) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc w m)
      (hd.sub (continuous_const.mul continuous_id')).continuousOn (f':=fun x => deriv d x - κ*1)
      (fun x hx => ((cv x hx).1.sub ((hasDerivAt_id' x).const_mul κ)).hasDerivWithinAt)
    intro x hx
    simpa using sub_nonneg.mpr (cv x hx).2
  have bound (x : ℝ) (hx : x ∈ Icc w m) : κ*(m-x) ≤ -d x := by
    have h := hs hx (right_mem_Icc.mpr hw.2) hx.2
    dsimp only at h
    linarith only [h,hdm]
  have hneg (x : ℝ) (hx : x ∈ Icc w m) : d x ≤ 0 := by
    linarith only [bound x hx,mul_nonneg hk.le (sub_nonneg.mpr hx.2)]
  have henergy : AntitoneOn (fun x => d x ^ 2 - 2*κ*e x) (Icc w m) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc w m)
      ((hd.pow 2).sub (continuous_const.mul ec)).continuousOn
      (f':=fun x => 2*d x*(deriv d x-κ))
    · intro x hx
      have H := (((cv x hx).1).pow 2).sub ((he x).const_mul (2*κ))
      convert! H.hasDerivWithinAt using 1
      norm_num
      ring
    intro x hx
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hneg _ (interior_subset hx)))
      (sub_nonneg.mpr (cv x hx).2)
  have energy (x : ℝ) (hx : x ∈ Icc w m) : 2*κ*(e x-e m) ≤ (d x)^2 := by
    have h := henergy hx (right_mem_Icc.mpr hw.2) hx.2
    dsimp only at h
    rw [hdm] at h
    linarith only [h]
  have barrier (hwP : e w = P) : d w+2*a*τ w < 0 := by
    have hn := hneg _ (left_mem_Icc.mpr hw.2)
    have hgap := energy _ (left_mem_Icc.mpr hw.2)
    rw [hwP] at hgap
    by_contra! hlt
    have hl : -d w ≤ 2*a*τ w := by linarith
    have hl' : -d w ≤ 2*a*B := hl.trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB w hw)) (by positivity))
    linarith only [hgap,hsharp,pow_le_pow_left₀ (neg_nonneg.mpr hn) hl' 2]
  have hleft : d w+2*a*τ w ≤ 0 := by
    rcases hw0 with h|h
    · have hn := hneg _ (left_mem_Icc.mpr hw.2)
      rw [h,hτ0,mul_zero,add_zero]
      rwa [h] at hn
    exact (barrier h).le
  have hright : 0 ≤ d m+2*a*τ m := by
    rw [hdm,zero_add]
    exact mul_nonneg (by positivity) hτm
  have hcont : Continuous (fun x => d x+2*a*τ x) := hd.add (continuous_const.mul hτ)
  obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc hw.2 hcont.continuousOn ⟨hleft,hright⟩
  have hc : IsCompact (Icc w m ∩ {x | d x + 2*a*τ x = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hcont continuous_const)
  obtain ⟨z,⟨hz,hroot⟩,hg⟩ := hc.exists_isGreatest ⟨v,hv,hv0⟩
  change d z + 2*a*τ z = 0 at hroot
  refine ⟨z,⟨hw.1.trans hz.1,hz.2⟩,by linarith only [hroot],?_,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hz.2),le_div_iff₀ hk]
    linarith only [bound z hz,hroot,mul_le_mul_of_nonneg_left (le_abs_self (τ z)) ha]
  · intro x hx
    have hwx : x ∈ Icc w m := ⟨hz.1.trans hx.1,hx.2⟩
    refine ⟨?_,?_,energy x hwx⟩
    · rcases eq_or_lt_of_le hwx.1 with hh|hh
      · have hz' : z = w := le_antisymm (hx.1.trans hh.ge) hz.1
        rw [hz'] at hroot
        rw [←hh]
        exact lt_of_le_of_ne (hcap w (left_mem_Icc.mpr hw.2)) (fun h => (barrier h).ne hroot)
      exact hi x ⟨hh,hx.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2),abs_of_nonpos (hneg x hwx)]
    exact bound x hwx
  intro x hx hx0
  exact le_antisymm (hg ⟨⟨hz.1.trans hx.1,hx.2⟩,show d x+2*a*τ x = 0 by linarith⟩) hx.1

/-- Every point between the center and the first match stays strictly below
the threshold. Only the sign of the shift at the center is needed. -/
theorem shift
    (he : ∀ x, HasDerivAt e (d x) x) (hd : Continuous d)
    (hdm : d m = 0) (hp : e m < P) (hk : 0 < κ) (ha : 0 ≤ a)
    (hcurv : ∀ x ∈ uIcc m 0, e x < P → ∃ b, HasDerivAt d b x ∧ κ ≤ b)
    (hτ : Continuous τ) (hτm : 0 ≤ m*τ m) (hτ0 : τ 0 = 0)
    (hB : ∀ x ∈ uIcc m 0, |τ x| ≤ B)
    (hsharp : 4*a^2*B^2 < 2*κ*(P-e m)) :
    ∃ z ∈ uIcc m 0, d z = -(2*a)*τ z ∧ |m-z| ≤ 2*a*|τ z|/κ ∧
      (∀ x ∈ uIcc m z, e x < P ∧ κ*|m-x| ≤ |d x| ∧
        2*κ*(e x-e m) ≤ (d x)^2) ∧
      ∀ x ∈ uIcc m z, d x = -(2*a)*τ x → x = z := by
  rcases le_total 0 m with h|h
  · rw [uIcc_of_ge h] at hcurv hB ⊢
    have htm : 0 ≤ τ m := by
      rcases eq_or_lt_of_le h with hm|hm
      · rw [←hm,hτ0]
      exact nonneg_of_mul_nonneg_right hτm hm
    obtain ⟨z,hz,hroot,hbound,hseg,hfirst⟩ :=
      shift_right he hd hdm h hp hk ha hcurv hτ htm hτ0 hB hsharp
    refine ⟨z,hz,hroot,hbound,?_⟩
    rw [uIcc_of_ge hz.2]
    exact ⟨hseg,hfirst⟩
  rw [uIcc_of_le h] at hcurv hB ⊢
  have he' (x : ℝ) : HasDerivAt (fun u => e (-u)) (-d (-x)) x := by
    convert! (he (-x)).comp x (hasDerivAt_id' x).neg using 1
    simp
  have hd' : Continuous (fun u => -d (-u)) := (hd.comp continuous_neg).neg
  have ht' : Continuous (fun u => -τ (-u)) := (hτ.comp continuous_neg).neg
  have hreflect {x : ℝ} (hx : x ∈ Icc 0 (-m)) : -x ∈ Icc m 0 :=
    ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hcurv' (x : ℝ) (hx : x ∈ Icc 0 (-m)) (hl : e (-x) < P) :
      ∃ b, HasDerivAt (fun u => -d (-u)) b x ∧ κ ≤ b := by
    obtain ⟨b,hb,hkb⟩ := hcurv _ (hreflect hx) hl
    refine ⟨b,?_,hkb⟩
    convert! (hb.comp x (hasDerivAt_id' x).neg).neg using 1
    simp
  have htm : 0 ≤ -τ (- -m) := by
    rw [neg_neg]
    rcases eq_or_lt_of_le h with hm|hm
    · rw [hm,hτ0,neg_zero]
    exact nonneg_of_mul_nonneg_right (a:=-m) (by rw [neg_mul_neg];exact hτm) (by linarith)
  obtain ⟨z,hz,hroot,hbound,hseg,hfirst⟩ := shift_right he' hd' (m:=-m) (P:=P)
    (by simp [hdm]) (by linarith) (by simpa using hp) hk ha hcurv' ht' htm
    (by simp [hτ0]) (B:=B) (fun _ hx => by simpa using hB _ (hreflect hx))
    (by simpa using hsharp)
  refine ⟨-z,hreflect hz,by linarith only [hroot],?_,?_⟩
  · rwa [show -m-z = -(m- -z) by ring,abs_neg,abs_neg] at hbound
  rw [uIcc_of_le (hreflect hz).1]
  have hx {x : ℝ} (hs : x ∈ Icc m (-z)) : -x ∈ Icc z (-m) :=
    ⟨by linarith only [hs.2],neg_le_neg hs.1⟩
  constructor
  · intro x hxx
    have hs := hseg _ (hx hxx)
    simp only [neg_neg,neg_sq,abs_neg] at hs
    rwa [show -m- -x = -(m-x) by ring,abs_neg] at hs
  intro x hxx hx0
  specialize hfirst _ (hx hxx)
  simp only [neg_neg] at hfirst
  linarith only [hfirst (by linarith only [hx0])]

#print axioms shift_right
#print axioms shift
end WitsExt.Site
