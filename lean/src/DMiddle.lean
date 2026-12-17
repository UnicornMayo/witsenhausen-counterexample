import DWindow

/-! Selection of the central risk center. We first select a center of
least modulus, allowing ties, and then orient so it is nonnegative.
The exact lists below show this is the middle center in the three-center
case and a nearer center in the two-center case. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set

variable {g : ℝ → ℝ} {l m r x y : ℝ}

def centralCenters (g : ℝ → ℝ) : Set ℝ := {x | Center g x ∧ |x| ≤ 7.50}

def NearestZero (g : ℝ → ℝ) (m : ℝ) : Prop :=
  Center g m ∧ ∀ x, Center g x → |m| ≤ |x|

/-- The left and right neighbors are the actual consecutive risk centers.
In the two-center case the right neighbor is the first positive exterior
center. Both lists are in strictly increasing order. -/
structure Central (g : ℝ → ℝ) (l m r : ℝ) : Prop where
  nearest : NearestZero g m
  nonneg : 0 ≤ m
  small : |m| < 3.50
  left : Consecutive g l m
  right : Consecutive g m r
  negative : -7.50 ≤ l ∧ l < 0
  positive : 0 < r
  gap_left : 6.02 < m-l ∧ m-l < 7.35
  gap_right : 6.02 < r-m ∧ r-m < 7.35
  cases :
    (centralCenters g = {l,m,r} ∧ m < 1.48 ∧ r ≤ 7.50) ∨
    (centralCenters g = {l,m} ∧ 0.15 < m ∧ 3.05 < |l| ∧ 7.50 < r ∧ r < 10.85)

theorem Location.select_nearest (h : Location g) (hg : Estimator g) :
    ∃ m, NearestZero g m := by
  obtain ⟨r,hr,_,hc,l,hp,hl,_⟩ := h.positive hg
  have lower (x : ℝ) (hx : Center g x) : min r (-l) ≤ |x| := by
    rcases le_or_gt x l with hh|hh
    · exact (min_le_right _ _).trans ((neg_le_neg hh).trans (neg_le_abs x))
    have hrx : r ≤ x := le_of_not_gt (fun h' => hp.empty x ⟨hh,h'⟩ hx)
    exact (min_le_left _ _).trans (hrx.trans (le_abs_self x))
  rcases le_total r (-l) with hh|hh
  · refine ⟨r,hc,fun x hx => ?_⟩
    simpa only [min_eq_left hh,abs_of_pos hr] using lower x hx
  refine ⟨l,hp.left,fun x hx => ?_⟩
  simpa only [min_eq_right hh,abs_of_nonpos hl] using lower x hx

theorem NearestZero.mirror (hm : NearestZero g m) (hg : Estimator g) :
    NearestZero (reflect g) (-m) := by
  refine ⟨mirror_center hg hm.1,fun x hx => ?_⟩
  simpa only [abs_neg] using hm.2 (-x) (unmirror_center hg hx)

theorem NearestZero.small (hm : NearestZero g m) (h : Location g) (hg : Estimator g) :
    |m| < 3.50 := by
  obtain ⟨x,hx,hu⟩ := h.select hg
  exact (hm.2 x hx).trans_lt hu

/-- Only the smaller center must belong to the central interval. -/
theorem Location.interior_gap (h : Location g) (hg : Estimator g)
    (hx : x ∈ centralCenters g) (hy : Center g y) (hxy : x < y) : 5.70 < y-x := by
  obtain ⟨n,hp,hn⟩ := h.next hg hx.1 hx.2
  have hny : n ≤ y := le_of_not_gt fun hy' => hp.empty y ⟨hxy,hy'⟩ hy
  exact hn.span.1.trans_le (sub_le_sub hny le_rfl)

theorem Location.middle_centers (h : Location g) (hg : Estimator g)
    (hm : NearestZero g m) (hn : 0 ≤ m) : ∃ l r, Central g l m r := by
  have ha := hm.small h hg
  have hb : m < 3.50 := (le_abs_self m).trans_lt ha
  have hmc : m ∈ centralCenters g := ⟨hm.1,by linarith only [ha]⟩
  obtain ⟨r,hr,_⟩ := h.next hg hm.1 hmc.2
  obtain ⟨u,hu,_⟩ := (h.mirror hg).next (reflect_estimator hg)
    (mirror_center hg hm.1) (by rw [abs_neg]; exact hmc.2)
  have hl : Consecutive g (-u) m := by
    simpa only [neg_neg] using unmirror_pair hg hu
  generalize -u = l at hl
  obtain ⟨hl₁,hl₂,_⟩ := h.six l m hl (by linarith [hl.ordered]) (by linarith)
  obtain ⟨hr₁,hr₂,_⟩ := h.six m r hr (by linarith) (by linarith [hr.ordered])
  have hln : l < 0 := by linarith
  obtain ⟨h₁,h₂,_⟩ := h.zero l m hl hln.le (by simpa using hn)
  have hnear := hm.2 l hl.left
  rw [abs_of_nonneg hn,abs_of_neg hln] at hnear
  have hfar : l < -3.05 := by linarith only [hnear,h₁]
  have hlc : l ∈ centralCenters g := ⟨hl.left,by rw [abs_of_neg hln]; linarith⟩
  have hrp : 0 < r := hn.trans_lt hr.ordered
  have listed (x : ℝ) (hx : x ∈ centralCenters g) : x = l ∨ x = m ∨ x = r := by
    rcases lt_trichotomy x l with hh|hh|hh
    · linarith only [h.interior_gap hg hx hl.left hh,(abs_le.mp hx.2).1,hfar]
    · exact .inl hh
    right
    rcases lt_trichotomy x m with hv|hv|hv
    · exact (hl.empty _ ⟨hh,hv⟩ hx.1).elim
    · exact .inl hv
    right
    rcases lt_trichotomy x r with hw|hw|hw
    · exact (hr.empty _ ⟨hv,hw⟩ hx.1).elim
    · exact hw
    have hrc : r ∈ centralCenters g :=
      ⟨hr.right,by rw [abs_of_pos hrp]; exact hw.le.trans (abs_le.mp hx.2).2⟩
    linarith only [h.interior_gap hg hrc hx.1 hw,(abs_le.mp hx.2).2,hr₁,hn]
  refine ⟨l,r,hm,hn,ha,hl,hr,⟨(abs_le.mp hlc.2).1,hln⟩,hrp,⟨hl₁,hl₂⟩,⟨hr₁,hr₂⟩,?_⟩
  rcases le_or_gt r 7.50 with hr'|hr'
  · left
    refine ⟨?_,by linarith,hr'⟩
    ext x
    simp only [mem_insert_iff,mem_singleton_iff]
    refine ⟨listed x,?_⟩
    rintro (rfl|rfl|rfl)
    · exact hlc
    · exact hmc
    exact ⟨hr.right,by rw [abs_of_pos hrp]; exact hr'⟩
  right
  refine ⟨?_,by linarith,by rw [abs_of_neg hln]; linarith,hr',by linarith⟩
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · intro hx
    rcases listed x hx with hh|hh|rfl
    · exact .inl hh
    · exact .inr hh
    exact (hr'.not_ge (abs_le.mp hx.2).2).elim
  rintro (rfl|rfl)
  · exact hlc
  exact hmc

theorem Location.central_alternative (h : Location g) (hg : Estimator g) :
    (∃ l m r, Central g l m r) ∨ (∃ l m r, Central (reflect g) l m r) := by
  obtain ⟨m,hm⟩ := h.select_nearest hg
  rcases le_total 0 m with hh|hh
  · obtain ⟨l,r,hc⟩ := h.middle_centers hg hm hh
    exact .inl ⟨l,m,r,hc⟩
  obtain ⟨l,r,hc⟩ := (h.mirror hg).middle_centers (reflect_estimator hg)
    (hm.mirror hg) (neg_nonneg.mpr hh)
  exact .inr ⟨l,-m,r,hc⟩

/-- Exact list of central risk centers in the original orientation. -/
theorem Location.central_lists (h : Location g) (hg : Estimator g) :
    (∃ a b, centralCenters g = {a,b} ∧ a < 0 ∧ 0 < b) ∨
    (∃ a b c, centralCenters g = {a,b,c} ∧ a < b ∧ b < c ∧ a < 0 ∧ 0 < c) := by
  rcases h.central_alternative hg with ⟨l,m,r,hc⟩|⟨l,m,r,hc⟩
  · rcases hc.cases with ⟨he,_⟩|⟨he,hm,_⟩
    · exact .inr ⟨l,m,r,he,hc.left.ordered,hc.right.ordered,hc.negative.2,hc.positive⟩
    exact .inl ⟨l,m,he,hc.negative.2,by linarith only [hm]⟩
  have hmem (x : ℝ) : x ∈ centralCenters g ↔ -x ∈ centralCenters (reflect g) := by
    constructor
    · exact fun hx => ⟨mirror_center hg hx.1,by rw [abs_neg]; exact hx.2⟩
    intro hx
    exact ⟨by simpa only [neg_neg] using unmirror_center hg hx.1,
      by simpa only [abs_neg] using hx.2⟩
  rcases hc.cases with ⟨he,_⟩|⟨he,hm,_⟩
  · right
    refine ⟨-r,-m,-l,?_,neg_lt_neg hc.right.ordered,neg_lt_neg hc.left.ordered,
      neg_lt_zero.mpr hc.positive,neg_pos.mpr hc.negative.2⟩
    ext x
    rw [hmem,he]
    simp only [mem_insert_iff,mem_singleton_iff,neg_eq_iff_eq_neg]
    tauto
  left
  refine ⟨-m,-l,?_,by linarith only [hm],neg_pos.mpr hc.negative.2⟩
  ext x
  rw [hmem,he]
  simp only [mem_insert_iff,mem_singleton_iff,neg_eq_iff_eq_neg,or_comm]

#print axioms Location.central_lists
#print axioms Location.select_nearest
#print axioms Location.middle_centers
#print axioms Location.central_alternative
end AppendixD
