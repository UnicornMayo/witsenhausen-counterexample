import SourceGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A comparison site is the unique zero of the shifted risk derivative
between a risk center and its first level crossing toward the origin. -/
namespace AppendixA
open Set
set_option maxHeartbeats 1400000

theorem first_level {e : ℝ → ℝ} {m P : ℝ} (hc : Continuous e) (hm : 0 ≤ m) (hp : e m < P) :
    ∃ w ∈ Icc 0 m, (w = 0 ∨ e w = P) ∧ (∀ x ∈ Icc w m, e x ≤ P) ∧
      (∀ x ∈ Ioc w m, e x < P) := by
  let S := Icc 0 m ∩ ({0} ∪ {x | P ≤ e x})
  have hs : IsCompact S := isCompact_Icc.inter_right
    (isClosed_singleton.union (isClosed_le continuous_const hc))
  obtain ⟨w,hw,hg⟩ := hs.exists_isGreatest ⟨0,⟨⟨le_rfl,hm⟩,Or.inl rfl⟩⟩
  have h0 := hw.1.1
  have hw' := hw.1.2
  have hi : ∀ x ∈ Ioc w m, e x < P := by
    intro x hx
    by_contra! h
    exact hx.1.not_ge (hg (show x ∈ S from ⟨⟨h0.trans hx.1.le,hx.2⟩,Or.inr h⟩))
  have he : e w ≤ P := by
    by_contra! h
    obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc' hw' hc.continuousOn ⟨hp.le,h.le⟩
    have hlt : w < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
    exact (hi x ⟨hlt,hx.2⟩).ne hxe
  refine ⟨w,hw.1,hw.2.imp_right (fun h => le_antisymm he h),?_,hi⟩
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl|h
  · exact he
  exact (hi _ ⟨h,hx.2⟩).le

theorem shifted_right {e d dd τ : ℝ → ℝ} {m P κ a B : ℝ}
    (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdm : d m = 0) (hm : 0 ≤ m) (hp : e m < P)
    (hk : 0 < κ) (ha : 0 ≤ a)
    (hcurv : ∀ x ∈ Icc 0 m, e x ≤ P → (∀ y ∈ Ioc x m, e y < P) → κ ≤ dd x)
    (hτ : Continuous τ) (hτ' : Monotone τ) (hτ0 : τ 0 = 0)
    (hB : ∀ x, |τ x| ≤ B) (hsharp : 2*a^2*B^2 < κ*(P-e m)) :
    ∃ w ∈ Icc 0 m, (w = 0 ∨ e w = P) ∧ (∀ x ∈ Icc w m, e x ≤ P) ∧
    (∀ x ∈ Ioc w m, e x < P) ∧
    ∃ z ∈ Icc w m, d z = -(2*a)*τ z ∧ κ*|m-z| ≤ 2*a*|τ z| ∧
      ∀ u ∈ Icc w m, d u = -(2*a)*τ u → u = z := by
  have hec : Continuous e := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  have hdc : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨w,hw,hw0,hp',hi⟩ := first_level hec hm hp
  have hcurv' (x : ℝ) (hx : x ∈ Icc w m) : κ ≤ dd x :=
    hcurv x ⟨hw.1.trans hx.1,hx.2⟩ (hp' x hx)
      (fun y hy => hi y ⟨lt_of_le_of_lt hx.1 hy.1,hy.2⟩)
  have hs : MonotoneOn (fun x => d x-κ*x) (Icc w m) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc w m)
      (hdc.sub (continuous_const.mul continuous_id')).continuousOn (f':=fun x => dd x - κ*1)
      (fun x _ => ((hd x).sub ((hasDerivAt_id' x).const_mul κ)).hasDerivWithinAt)
    intro x hx
    simpa using sub_nonneg.mpr (hcurv' x (interior_subset hx))
  have hneg (x : ℝ) (hx : x ∈ Icc w m) : d x ≤ 0 := by
    have h := hs hx (right_mem_Icc.mpr hw.2) hx.2
    dsimp only at h
    linarith [mul_le_mul_of_nonneg_left hx.2 hk.le]
  have henergy : AntitoneOn (fun x => d x ^ 2 - 2*κ*e x) (Icc w m) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc w m)
      ((hdc.pow 2).sub (continuous_const.mul hec)).continuousOn
      (f':=fun x => 2*d x*(dd x-κ))
    · intro x hx
      have H := ((hd x).pow 2).sub ((he x).const_mul (2*κ))
      convert! H.hasDerivWithinAt using 1
      norm_num
      ring
    intro x hx
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hneg _ (interior_subset hx)))
      (sub_nonneg.mpr (hcurv' x (interior_subset hx)))
  have hleft : d w+2*a*τ w ≤ 0 := by
    have hn := hneg _ (left_mem_Icc.mpr hw.2)
    rcases hw0 with h|h
    · rw [h,hτ0,mul_zero,add_zero];rwa [h] at hn
    have hgap := henergy (left_mem_Icc.mpr hw.2) (right_mem_Icc.mpr hw.2) hw.2
    dsimp only at hgap
    rw [hdm,h] at hgap
    by_contra! hlt
    have hl : -d w < 2*a*τ w := by linarith
    have hl' : -d w < 2*a*B := hl.trans_le
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB w)) (by positivity))
    linarith only [hgap,hsharp,mul_self_lt_mul_self (by linarith : 0 ≤ -d w) hl']
  have hright : 0 ≤ d m+2*a*τ m := by
    rw [hdm,zero_add]
    exact mul_nonneg (by positivity) (hτ0 ▸ hτ' hm)
  have hcont : Continuous (fun x => d x+2*a*τ x) := hdc.add (continuous_const.mul hτ)
  obtain ⟨z,hz,hroot⟩ := intermediate_value_Icc hw.2 hcont.continuousOn ⟨hleft,hright⟩
  dsimp only at hroot
  refine ⟨w,hw,hw0,hp',hi,z,hz,by linarith,?_,?_⟩
  · have hs' := hs hz (right_mem_Icc.mpr hw.2) hz.2
    dsimp only at hs'
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
    linarith only [hs',hdm,hroot,mul_le_mul_of_nonneg_left (le_abs_self (τ z)) ha]
  intro u hu hdu
  rcases lt_trichotomy u z with hlt|heq|hgt
  · have h := hs hu hz hlt.le
    dsimp only at h
    linarith [mul_lt_mul_of_pos_left hlt hk,mul_le_mul_of_nonneg_left (hτ' hlt.le) ha]
  · exact heq
  · have h := hs hz hu hgt.le
    dsimp only at h
    linarith [mul_lt_mul_of_pos_left hgt hk,mul_le_mul_of_nonneg_left (hτ' hgt.le) ha]

theorem shifted_site {e d dd τ : ℝ → ℝ} {m P κ a B : ℝ}
    (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdm : d m = 0) (hp : e m < P)
    (hk : 0 < κ) (ha : 0 ≤ a)
    (hcurv : ∀ x ∈ uIcc m 0, e x ≤ P → (∀ y ∈ uIcc m x, y ≠ x → e y < P) → κ ≤ dd x)
    (hτ : Continuous τ) (hτ' : Monotone τ) (hτ0 : τ 0 = 0)
    (hB : ∀ x, |τ x| ≤ B) (hsharp : 2*a^2*B^2 < κ*(P-e m)) :
    ∃ w ∈ uIcc m 0, (w = 0 ∨ e w = P) ∧ (∀ x ∈ uIcc m w, e x ≤ P) ∧
    (∀ x ∈ uIcc m w, x ≠ w → e x < P) ∧
    ∃ z ∈ uIcc m w, d z = -(2*a)*τ z ∧ κ*|m-z| ≤ 2*a*|τ z| ∧
      ∀ u ∈ uIcc m w, d u = -(2*a)*τ u → u = z := by
  rcases le_total 0 m with h|h
  · rw [uIcc_of_ge h] at hcurv ⊢
    obtain ⟨w,hw,hs,hl,hi,hz⟩ := shifted_right he hd hdm h hp hk ha
      (fun x hx hlow hstep => hcurv x hx hlow (by
        rw [uIcc_of_ge hx.2]
        exact fun y hy hne => hstep y ⟨lt_of_le_of_ne hy.1 (Ne.symm hne),hy.2⟩)) hτ hτ' hτ0 hB hsharp
    refine ⟨w,hw,hs,?_⟩
    rw [uIcc_of_ge hw.2]
    exact ⟨hl,fun x hx hn => hi x ⟨lt_of_le_of_ne hx.1 (Ne.symm hn),hx.2⟩,hz⟩
  rw [uIcc_of_le h] at hcurv ⊢
  have he' (x : ℝ) : HasDerivAt (fun u => e (-u)) (-d (-x)) x := by
    convert! (he (-x)).comp x (hasDerivAt_id' x).neg using 1
    simp
  have hd' (x : ℝ) : HasDerivAt (fun u => -d (-u)) (dd (-x)) x := by
    convert! ((hd (-x)).comp x (hasDerivAt_id' x).neg).neg using 1
    simp
  have hτc : Continuous (fun u => -τ (-u)) := (hτ.comp continuous_neg).neg
  have hτm : Monotone (fun u => -τ (-u)) := fun _ _ hx => neg_le_neg (hτ' (neg_le_neg hx))
  obtain ⟨w,hw,hs,hl,hi,z,hz,hroot,hdist,huniq⟩ := shifted_right he' hd' (m:=-m) (P:=P)
    (by simp [hdm]) (by linarith) (by simpa using hp) hk ha
    (fun x hx hx' hstep => hcurv (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ hx' (by
      rw [uIcc_of_le (show m ≤ -x by linarith [hx.2])]
      intro y hy hn
      have hy' : y < -x := lt_of_le_of_ne hy.2 hn
      simpa using hstep (-y) ⟨by linarith,neg_le_neg hy.1⟩))
    hτc hτm (by simp [hτ0]) (B:=B) (fun x => by simpa using hB (-x)) (by simpa using hsharp)
  have hw' : -w ∈ Icc m 0 := ⟨by linarith [hw.2],by linarith [hw.1]⟩
  refine ⟨-w,hw',hs.imp_left (fun h => by rw [h,neg_zero]),?_⟩
  rw [uIcc_of_le hw'.1]
  have hx {x : ℝ} (h : x ∈ Icc m (-w)) : -x ∈ Icc w (-m) :=
    ⟨by linarith [h.2],neg_le_neg h.1⟩
  refine ⟨fun x h => by simpa using hl _ (hx h),?_, -z, ⟨by linarith [hz.2],by linarith [hz.1]⟩,
    ?_,?_,?_⟩
  · intro x hx' hn
    simpa using hi (-x) ⟨lt_of_le_of_ne (hx hx').1 (by intro hh;apply hn;linarith),(hx hx').2⟩
  · linarith
  · rwa [show -m-z = -(m- -z) by ring,abs_neg,abs_neg] at hdist
  intro u hu heq
  specialize huniq (-u) (hx hu)
  simp only [neg_neg] at huniq
  linarith [huniq (by linarith)]

open AppendixC.Source
theorem site_type1 {e d dd : ℝ → ℝ} {m : ℝ}
    (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdm : d m = 0) (hem : e m ≤ 0.11) (hcurv : ∀ x, 1.24 - 4*e x ≤ dd x) :
    ∃ z, z ∈ uIcc m 0 ∧ d z = -(2/25)*tilt z ∧ |m-z| < 0.15 ∧ e z ≤ 0.12 ∧
      ∀ w ∈ uIcc m z, d w = -(2/25)*tilt w → w = z := by
  have ht : Continuous tilt := by unfold tilt; fun_prop
  have htm : Monotone tilt := by
    intro x y h
    unfold tilt
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have hbound (x : ℝ) : |tilt x| ≤ 1.4 := by
    rw [tilt,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨w,hw,_,hl,_,z,hz,hroot,hdist,hu⟩ := shifted_site he hd hdm
    (show e m < 0.12 by linarith) (show (0:ℝ) < 0.76 by norm_num) (show (0:ℝ) ≤ 1/25 by norm_num)
    (fun x _ hx _ => by linarith [hcurv x]) ht htm (by norm_num [tilt]) hbound (by linarith)
  have hs : uIcc m w ⊆ uIcc m 0 := uIcc_subset_uIcc left_mem_uIcc hw
  have hz' : uIcc m z ⊆ uIcc m w := uIcc_subset_uIcc left_mem_uIcc hz
  refine ⟨z,hs hz,by linarith,by linarith [hbound z],hl z hz,?_⟩
  intro v hv h
  exact hu v (hz' hv) (by linarith)

#print axioms shifted_site
#print axioms site_type1
end AppendixA
