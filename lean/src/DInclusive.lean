import DChain
/-! D.7 includes the endpoint y = 7.50. The original strict
predicate for the exterior induction is retained in the archive. -/
noncomputable section
namespace AppendixD
open AppendixA Set
set_option maxHeartbeats 1600000
variable {S g : ℝ → ℝ} {y L U s t n : ℝ}

structure Inclusive (S g : ℝ → ℝ) (y L : ℝ) : Prop where
  acc : Accurate g y
  range : 7.50 ≤ y ∧ y ≤ 25.22
  span : 2.08 ≤ y-L ∧ y-L ≤ 4.35
  start : Short g y L (branch g y L)
  inside : ∀ x ∈ Ioo L y, Short g y x (S x)
  earlier : ∀ x, x < L → S x ≤ branch g y L-4.88
  small : y ≤ 10.90 → 2.70 ≤ y-L ∧ risk g y ≤ 0.11

theorem Inclusive.segment (h : Inclusive S g y L) (hS : Response S g)
    (hd : Departure g y U s t) : Segment S g y L U := by
  have hl : L < y := by linarith [h.span.1]
  have hr : y < U := by linarith [hd.lower]
  have hb (x : ℝ) (hx : x ∈ Ioo L U) : Short g y x (S x) := by
    rcases lt_or_ge x y with hv|hv
    · exact h.inside x ⟨hx.1,hv⟩
    exact hd.before ⟨hv,hx.2⟩ (hS.best x)
  refine ⟨⟨hd.est,h.acc,hl,hr,?_⟩,fun x hx => ((hb x hx).value hd.est).symm,
    ⟨by linarith [h.span.2], hd.upper⟩,by linarith [hd.upper,h.span.2]⟩
  intro x hx
  rcases hx.1.eq_or_lt with rfl|ha
  · exact h.start
  rcases hx.2.eq_or_lt with rfl|he
  · rw [hd.old.value hd.est]
    exact hd.old
  rw [(hb x ⟨ha,he⟩).value hd.est]
  exact hb x ⟨ha,he⟩

theorem Inclusive.bound (h : Inclusive S g y L) (hg : Estimator g) :
    ∀ x, x < L → S x ≤ y-4.75 := by
  intro x hx
  have ha := h.acc.ub hg h.start.best (by linarith [h.span.1])
  linarith [h.earlier x hx]

theorem Inclusive.first (h : Inclusive S g y L) (hS : Response S g)
    (hd : Departure g y U s t) : 4.03 < t-y ∧ 3.60 < t-s := by
  have ha := h.segment hS hd
  have hw := hd.upper
  have hz := hd.lower
  have hb := hd.far
  have he := abs_of_nonneg (show 0 ≤ U-y by linarith)
  rcases le_total y 10.90 with hl|hl
  · obtain ⟨hc,hp⟩ := h.small hl
    have hu : s-y ≤ 0.098*(U-y) := by linarith [(abs_le.mp (hd.old.strong hp)).2]
    have ht : 4.04 < t-y := by
      by_contra! hsmall
      exact Switch.first_low hS.fit h.range.1 hz.le hw
        (by linarith [hd.test] : risk g t ≤ 0.11+0.04*(U-y)^2)
        (hd.earlier hS (by linarith))
        (ha.earlier hc hsmall (by norm_num) (fun x hx => (ha.short x hx).strong hp) hz)
        (hd.later hS)
    exact ⟨by linarith,by linarith⟩
  have hu : s-y ≤ 0.133*(U-y) := by linarith [(abs_le.mp hd.old.shift).2]
  have ht : 4.19 < t-y := by
    by_contra! hsmall
    exact Switch.first_high hS.fit hl hz.le hw
      (by linarith [hd.test,h.acc.low] : risk g t ≤ 0.17+0.04*(U-y)^2)
      (hd.earlier hS (by linarith))
      (ha.earlier h.span.1 hsmall (by norm_num) (fun x hx => (ha.short x hx).shift) hz)
      (hd.later hS)
  exact ⟨by linarith,by linarith⟩

theorem Inclusive.isolate (h : Inclusive S g y L) (hS : Response S g)
    (hd : Departure g y U s t) : Isolated S g y L U := by
  apply AppendixD.isolate
  · intro x hx
    linarith [h.earlier x hx]
  intro x hx
  rw [hd.old.value hd.est]
  linarith [(h.first hS hd).2,hd.after hx (hS.best x)]

theorem Inclusive.second (h : Inclusive S g y L) (hS : Response S g)
    (hd : Departure g y U s t) (hn : Eligible g y n) :
    5.10 < t-y ∧ 4.88 < t-s := by
  have ha := h.segment hS hd
  obtain ⟨p,_,hp,hb⟩ := ha.tight hS (h.isolate hS hd)
  have hl : p ≤ 0.047 := by linarith [h.acc.low]
  have he (x : ℝ) (hx : x ∈ Icc L U) : |branch g y x-y| ≤ 0.047*|x-y| :=
    (hb _ hx).1.trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  have hu : s-y ≤ 0.047*(U-y) := by
    have hh := he U (right_mem_Icc.mpr (ha.left.trans ha.right).le)
    rw [hd.old.value hd.est,abs_of_nonneg (show 0 ≤ U-y by linarith [hd.lower])] at hh
    exact (abs_le.mp hh).2
  have hf := (h.first hS hd).1
  have hr := hd.lower
  have hw := hd.upper
  have ht : 5.10 < t-y := by
    by_contra! hs
    have hj : risk g t ≤ 0.212 := by
      by_contra! hv
      exact hs.not_gt (recognition_energy hd hn.2.2 hn.1 hn.2.1 hf hv)
    rcases le_total y 10.90 with hm|hm
    · exact Switch.second_low hS.fit h.range.1 hr.le hw hj
        (hd.earlier hS (by linarith)) (ha.earlier (h.small hm).1 hs (by norm_num) he hr)
        (hd.later hS)
    exact Switch.second_high hS.fit hm hr.le hw hj
      (hd.earlier hS (by linarith)) (ha.earlier h.span.1 hs (by norm_num) he hr)
      (hd.later hS)
  exact ⟨ht,recognition_jump ht hu hw⟩

theorem recognize_inclusive (h : Inclusive S g y L) (hS : Response S g) (hd : Departure g y U s t) :
    4.03 < t-y ∧ 3.60 < t-s ∧
    (∀ x ∈ Icc L U, rate g y x < 0.047) ∧
    (∀ n, Eligible g y n → Tie g y n U s t ∧ 5.10 < t-y ∧ 4.88 < t-s) := by
  obtain ⟨p,_,hp,hb⟩ := (h.segment hS hd).tight hS (h.isolate hS hd)
  exact ⟨(h.first hS hd).1,(h.first hS hd).2,
    fun x hx => (hb x hx).2.trans_lt (by linarith [h.acc.low]),
    fun _ hn => ⟨hd.continues hn.2.2 hn.1 hn.2.1,h.second hS hd hn⟩⟩

theorem Incoming.inclusive (h : Incoming S g y L) : Inclusive S g y L :=
  ⟨h.acc,⟨h.range.1.le,h.range.2⟩,h.span,h.start,h.inside,h.earlier,h.small⟩

theorem recognize_at_switch (h : Inclusive S g y L) (hS : Response S g)
    (ht : Force.Optimal S g) :
    ∃ U s t, Departure g y U s t ∧ 4.03 < t-y ∧ 3.60 < t-s ∧
      (∀ x ∈ Icc L U, rate g y x < 0.047) ∧
      (∀ n, Eligible g y n → Tie g y n U s t ∧ 5.10 < t-y ∧ 4.88 < t-s) := by
  obtain ⟨U,s,t,hd⟩ := forced_switch hS.fit.regular h.acc hS.fit.measurable hS.best ht
    h.range.1 h.range.2 h.span.2 (h.bound hS.fit.regular)
  exact ⟨U,s,t,hd,recognize_inclusive h hS hd⟩
end AppendixD
