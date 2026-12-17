import DLocated

/-! The upstream location theorem is an input about Gaussian risk centers.
It contains no hypotheses about the minimizing actions or switches. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set
set_option maxHeartbeats 1600000
variable {g : ℝ → ℝ} {l m n p u : ℝ}

structure Consecutive (g : ℝ → ℝ) (m n : ℝ) : Prop where
  left : Center g m
  right : Center g n
  ordered : m < n
  empty : ∀ x ∈ Ioo m n, ¬ Center g x

def Row (g : ℝ → ℝ) (h a b c : ℝ) :=
  ∀ m n, Consecutive g m n → m ≤ h → -h ≤ n →
    a < n-m ∧ n-m < b ∧ risk g m ≤ c ∧ risk g n ≤ c

structure Location (g : ℝ → ℝ) : Prop where
  left : ∃ l, l < -7.50 ∧ Center g l
  right : ∃ r, 7.50 < r ∧ Center g r
  zero : Row g 0 6.10 7 0.11
  middle : Row g 4.75 6.03 7.35 0.11
  six : Row g 6 6.02 7.35 0.13
  outer : Row g 7.50 5.70 7.70 0.17
  low : ∀ m, Center g m → |m| ≤ 10.90 → risk g m ≤ 0.11

theorem mirror_center (hg : Estimator g) (hm : Center g m) : Center (reflect g) (-m) := by
  obtain ⟨hp,hs⟩ := (center_iff_stationary hg).mp hm
  rw [center_iff_stationary (reflect_estimator hg),reflect_slope,reflect_risk,hs,neg_zero]
  exact ⟨hp,rfl⟩

theorem unmirror_center (hg : Estimator g) (hm : Center (reflect g) m) : Center g (-m) := by
  simpa only [reflect_twice] using mirror_center (reflect_estimator hg) hm

theorem unmirror_pair (hg : Estimator g) (h : Consecutive (reflect g) m n) :
    Consecutive g (-n) (-m) := by
  refine ⟨unmirror_center hg h.right,unmirror_center hg h.left,neg_lt_neg h.ordered,?_⟩
  intro x hx hc
  exact h.empty (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ (mirror_center hg hc)

theorem Row.mirror {h a b c : ℝ} (hr : Row g h a b c) (hg : Estimator g) :
    Row (reflect g) h a b c := by
  intro m n hp hm hn
  obtain ⟨lo,hi,lw,rw'⟩ := hr _ _ (unmirror_pair hg hp) (by linarith) (by linarith)
  rw [show risk (reflect g) m = risk g (-m) by simpa only [neg_neg] using reflect_risk g (-m),
    show risk (reflect g) n = risk g (-n) by simpa only [neg_neg] using reflect_risk g (-n)]
  exact ⟨by linarith,by linarith,rw',lw⟩

theorem Location.mirror (h : Location g) (hg : Estimator g) : Location (reflect g) := by
  obtain ⟨l,hl,ha⟩ := h.left
  obtain ⟨r,hr,hb⟩ := h.right
  refine ⟨⟨-r,by linarith,mirror_center hg hb⟩,⟨-l,by linarith,mirror_center hg ha⟩,
    h.zero.mirror hg,h.middle.mirror hg,h.six.mirror hg,h.outer.mirror hg,?_⟩
  intro m hm hu
  have hv := h.low (-m) (unmirror_center hg hm) (by rwa [abs_neg])
  simpa only [reflect_twice,neg_neg,reflect_risk] using
    (show risk (reflect g) (- -m) ≤ 0.11 by rwa [reflect_risk])

theorem Location.located (h : Location g) (hg : Estimator g)
    (hc : Consecutive g m n) (hl : m ≤ 7.50) (hr : -7.50 ≤ n) : Located g m n := by
  obtain ⟨a,b,c,d⟩ := h.outer m n hc hl hr
  refine ⟨⟨((center_iff_stationary hg).mp hc.left).2,c⟩,
    ⟨((center_iff_stationary hg).mp hc.right).2,d⟩,⟨hl,hr⟩,⟨a,b⟩,?_,?_,
    h.low m hc.left,h.low n hc.right⟩
  · exact fun ha hb => (h.six _ _ hc ha hb).1
  intro ha hb
  obtain ⟨he,_,hf⟩ := h.middle _ _ hc ha hb
  exact ⟨he,hf⟩

theorem Location.nearest (h : Location g) (hg : Estimator g) (hp : p ≤ 7.50) :
    ∃ n, p < n ∧ Center g n ∧ ∀ v, p < v → Center g v → n ≤ v := by
  let A := {v | p < v ∧ Center g v}
  obtain ⟨r,hr,hc⟩ := h.right
  have hb : BddBelow A := ⟨p,fun _ hv => hv.1.le⟩
  have ha : A.Nonempty := ⟨r,hp.trans_lt hr,hc⟩
  obtain ⟨n,hn,hh⟩ := exists_lt_of_csInf_lt ha (show sInf A < sInf A+1 by linarith)
  refine ⟨n,hn.1,hn.2,?_⟩
  intro v hv hv'
  have hl := csInf_le hb (show v ∈ A from ⟨hv,hv'⟩)
  by_contra! hlt
  obtain ⟨hp',hm⟩ := (center_iff_stationary hg).mp hn.2
  obtain ⟨hp'',hm'⟩ := (center_iff_stationary hg).mp hv'
  have hgap := center_spacing hg hm hm' hp' hp'' hlt.ne'
  rw [abs_of_pos (sub_pos.mpr hlt)] at hgap
  linarith

theorem Location.next (h : Location g) (hg : Estimator g) (hm : Center g m)
    (hp : |m| ≤ 7.50) : ∃ n, Consecutive g m n ∧ Located g m n := by
  obtain ⟨n,hn,hc,hb⟩ := h.nearest hg (abs_le.mp hp).2
  have ht : Consecutive g m n := ⟨hm,hc,hn,fun x hx hx' => hx.2.not_ge (hb x hx.1 hx')⟩
  exact ⟨n,ht,h.located hg ht (abs_le.mp hp).2 ((abs_le.mp hp).1.trans hn.le)⟩

theorem Location.positive (h : Location g) (hg : Estimator g) :
    ∃ n, 0 < n ∧ n < 7 ∧ Center g n ∧ ∃ l, Consecutive g l n ∧ l ≤ 0 ∧ n-l < 7 := by
  obtain ⟨n,hn,hc,hb⟩ := h.nearest hg (by norm_num : (0:ℝ) ≤ 7.50)
  obtain ⟨v,hv,ha,hw⟩ := (h.mirror hg).nearest (reflect_estimator hg) (by linarith : -n ≤ 7.50)
  have hv' := unmirror_center hg ha
  have hl : -v ≤ 0 := by
    by_contra! hh
    linarith [hb (-v) hh hv']
  have hp : Consecutive g (-v) n := by
    refine ⟨hv',hc,by linarith,?_⟩
    intro x hx hx'
    linarith [hw (-x) (by linarith [hx.2]) (mirror_center hg hx'),hx.1]
  have hu := (h.zero _ _ hp hl (by linarith)).2.1
  exact ⟨n,hn,by linarith,hc,-v,hp,hl,hu⟩

theorem Location.select (h : Location g) (hg : Estimator g) :
    ∃ m, Center g m ∧ |m| < 3.50 := by
  obtain ⟨n,hn,_,hc,l,hp,hl,hu⟩ := h.positive hg
  rcases lt_or_ge n 3.50 with ht|ht
  · exact ⟨n,hc,abs_lt.mpr ⟨by linarith,ht⟩⟩
  exact ⟨l,hp.left,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
#print axioms Location.select
end AppendixD
