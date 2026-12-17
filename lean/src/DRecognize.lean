import DBridge
import DScoreFinal

/-! Identification at the first outward switch, without any condition
on which of the minimizing actions the sender selects at the switch. -/
noncomputable section
namespace AppendixD
open AppendixA Set
set_option maxHeartbeats 1500000
variable {S g : ℝ → ℝ} {y L U x s t d c n p : ℝ}

theorem Segment.earlier (h : Segment S g y L U) (hc : c ≤ y-L)
    (ht : t-y ≤ d) (hp : 0 ≤ p)
    (hbound : ∀ x ∈ Icc L U, |branch g y x-y| ≤ p*|x-y|) (hr : 2.20 < U-y) :
    ∀ x ∈ Ioo (y-c) (y+2.20), t-S x ≤ d+p*max (y-x) 0 := by
  intro x hx
  have hx' : x ∈ Ioo L U := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [h.agrees hx']
  have hm := hbound x (Ioo_subset_Icc_self hx')
  rcases le_total x y with ha|ha
  · rw [max_eq_left (sub_nonneg.mpr ha)]
    rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr ha)] at hm
    linarith [(abs_le.mp hm).1]
  have hb := h.strict.monotoneOn ⟨h.left.le,h.right.le⟩ (Ioo_subset_Icc_self hx') ha
  rw [h.fixed] at hb
  linarith only [ht,hb,mul_nonneg hp (le_max_right (y-x) 0)]

theorem Departure.earlier (h : Departure g y U s t) (hS : Response S g) (hd : d ≤ t-s) :
    ∀ x, x < y+(U-y) → d ≤ t-S x := by
  intro x hx
  linarith [action_order h.est (hS.best x) h.old.best (by linarith : x < U)]

theorem Departure.later (h : Departure g y U s t) (hS : Response S g) :
    ∀ x, y+(U-y) < x → t ≤ S x :=
  fun x hx => (h.after (by linarith : U < x) (hS.best x)).le

theorem Departure.test (h : Departure g y U s t) :
    risk g t ≤ risk g y + 0.04*(U-y)^2 := by
  have hc := h.new y
  unfold cost at hc
  linarith only [hc,sq_nonneg (t-U)]

theorem Incoming.first (h : Incoming S g y L) (hS : Response S g)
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
      exact Switch.first_low hS.fit h.range.1.le hz.le hw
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

theorem Incoming.isolate (h : Incoming S g y L) (hS : Response S g)
    (hd : Departure g y U s t) : Isolated S g y L U := by
  apply AppendixD.isolate
  · intro x hx
    linarith [h.earlier x hx]
  intro x hx
  rw [hd.old.value hd.est]
  linarith [(h.first hS hd).2,hd.after hx (hS.best x)]

theorem Incoming.second (h : Incoming S g y L) (hS : Response S g)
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
    · exact Switch.second_low hS.fit h.range.1.le hr.le hw hj
        (hd.earlier hS (by linarith)) (ha.earlier (h.small hm).1 hs (by norm_num) he hr)
        (hd.later hS)
    exact Switch.second_high hS.fit hm hr.le hw hj
      (hd.earlier hS (by linarith)) (ha.earlier h.span.1 hs (by norm_num) he hr)
      (hd.later hS)
  exact ⟨ht,recognition_jump ht hu hw⟩

theorem recognize (h : Incoming S g y L) (hS : Response S g) (hd : Departure g y U s t) :
    4.03 < t-y ∧ 3.60 < t-s ∧
    (∀ x ∈ Icc L U, rate g y x < 0.047) ∧
    (∀ n, Eligible g y n → Tie g y n U s t ∧ 5.10 < t-y ∧ 4.88 < t-s) := by
  obtain ⟨p,_,hp,hb⟩ := (h.segment hS hd).tight hS (h.isolate hS hd)
  exact ⟨(h.first hS hd).1,(h.first hS hd).2,
    fun x hx => (hb x hx).2.trans_lt (by linarith [h.acc.low]),
    fun _ hn => ⟨hd.continues hn.2.2 hn.1 hn.2.1,h.second hS hd hn⟩⟩
#print axioms recognize
end AppendixD
