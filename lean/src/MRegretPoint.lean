import MRegretPointData

/-! The pointwise estimate in Theorem 4.9 for arbitrary minimizing actions
and an arbitrary finite family of distinct switches. In the upward case
we successively remove the rightmost switch, and in the downward case
the leftmost switch. At each active switch all remaining fractions are
unchanged after replacing the proposed action by the relevant endpoint. -/
noncomputable section
namespace MainPaper.Cross
set_option maxHeartbeats 2000000

variable {a : ℝ} {e : ℝ → ℝ} {j : Jump} {x v w : ℝ}

private theorem lift_cost (ha : 0 < a) (hj : j.Valid a e)
    (hw : ∀ t, cost a e x w ≤ cost a e x t) (hv : w ≤ v)
    (hne : j.frac x v ≠ 0) :
    j.l ≤ v ∧ 2*a*(j.size * (|x-j.x| * j.frac x v)) ≤
      cost a e x v - cost a e x j.l := by
  have hx : x ≤ j.x := by
    by_contra h
    have hr := minimizing_order ha (lt_of_not_ge h) hj.2.2 hw
    exact hne ((fraction_high hj.1 (hr.trans hv) x).trans (ite_eq_right h))
  have hl : j.l ≤ v := by
    by_contra h
    exact hne ((fraction_low hj.1 (lt_of_not_ge h).le x).trans (ite_eq_left hx))
  refine ⟨hl,?_⟩
  have hd : 0 < j.size := sub_pos.mpr hj.1
  have hf : j.size * j.frac x v ≤ v-j.l := by
    rw [← le_div_iff₀' hd, Jump.frac,ite_eq_left hx]
    exact max_le (div_nonneg (sub_nonneg.mpr hl) hd.le) (min_le_right _ _)
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  have he := hj.2.1 v
  unfold cost at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hf
    (mul_nonneg (mul_nonneg zero_le_two ha.le) (sub_nonneg.mpr hx))]

private theorem lower_cost (ha : 0 < a) (hj : j.Valid a e)
    (hw : ∀ t, cost a e x w ≤ cost a e x t) (hv : v ≤ w)
    (heq : x ≠ j.x) (hne : j.frac x v ≠ 0) :
    v ≤ j.r ∧ 2*a*(j.size * (|x-j.x| * j.frac x v)) ≤
      cost a e x v - cost a e x j.r := by
  have hx : j.x < x := by
    by_contra h
    have hl := minimizing_order ha (lt_of_le_of_ne (le_of_not_gt h) heq) hw hj.2.1
    exact hne ((fraction_low hj.1 (hv.trans hl) x).trans (ite_eq_left (le_of_not_gt h)))
  have hr : v ≤ j.r := by
    by_contra h
    exact hne ((fraction_high hj.1 (lt_of_not_ge h).le x).trans (ite_eq_right hx.not_ge))
  refine ⟨hr,?_⟩
  have hd : 0 < j.size := sub_pos.mpr hj.1
  have hf : j.size * j.frac x v ≤ j.r-v := by
    rw [← le_div_iff₀' hd, Jump.frac,ite_eq_right hx.not_ge]
    exact max_le (div_nonneg (sub_nonneg.mpr hr) hd.le) (min_le_right _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr hx.le)]
  have he := hj.2.2 v
  unfold cost at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hf
    (mul_nonneg (mul_nonneg zero_le_two ha.le) (sub_nonneg.mpr hx.le))]

theorem point {ι : Type*} [Fintype ι] (J : ι → Jump) {a : ℝ} {e : ℝ → ℝ}
    (ha : 0 < a) (hj : ∀ i, (J i).Valid a e)
    (hx : Function.Injective (fun i => (J i).x))
    (x v w : ℝ) (hw : ∀ s, cost a e x w ≤ cost a e x s) :
    2*a*(∑ i, (J i).size * (|x-(J i).x| * (J i).frac x v)) ≤
      cost a e x v - cost a e x w := by
  classical
  let F (v : ℝ) (i : ι) := (J i).size * (|x-(J i).x| * (J i).frac x v)
  suffices ∀ s : Finset ι, ∀ t : ℝ, 2*a*(∑ i ∈ s, F t i) ≤ cost a e x t - cost a e x w from
    this Finset.univ v
  intro s
  refine Finset.strongInductionOn s ?_
  intro s ih t
  have step (i : ι) (hi : i ∈ s) (z : ℝ)
      (hf : ∀ k ∈ s.erase i, (J k).frac x t = (J k).frac x z)
      (hz : 2*a*F t i ≤ cost a e x t-cost a e x z) :
      2*a*(∑ i ∈ s, F t i) ≤ cost a e x t-cost a e x w := by
    have he : ∑ k ∈ s.erase i, F t k = ∑ k ∈ s.erase i, F z k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      unfold F
      rw [hf k hk]
    rw [← Finset.add_sum_erase s (F t) hi,he,mul_add]
    linarith only [hz,ih (s.erase i) (Finset.erase_ssubset hi) z]
  have skip (i : ι) (hi : i ∈ s) (hz : F t i = 0) :
      2*a*(∑ i ∈ s, F t i) ≤ cost a e x t-cost a e x w :=
    step i hi t (fun _ _ => rfl) (by simp [hz])
  rcases s.eq_empty_or_nonempty with hs|hs
  · rw [hs,Finset.sum_empty,mul_zero]
    exact sub_nonneg.mpr (hw t)
  rcases le_total w t with ht|ht
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => (J i).x) hs
    by_cases hz : (J i).frac x t = 0
    · exact skip i hi (by simp [F,hz])
    obtain ⟨hl,hc⟩ := lift_cost ha (hj i) hw ht hz
    refine step i hi (J i).l ?_ hc
    intro k hk
    obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
    have hlt : (J k).x < (J i).x := lt_of_le_of_ne (hmax k hks) (hx.ne hki)
    have hr := ordered_jumps ha (hj k) (hj i) hlt
    exact (fraction_high (hj k).1 (hr.trans hl) x).trans (fraction_high (hj k).1 hr x).symm
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun i => (J i).x) hs
  by_cases heq : x = (J i).x
  · exact skip i hi (by simp [F,heq])
  by_cases hz : (J i).frac x t = 0
  · exact skip i hi (by simp [F,hz])
  obtain ⟨hr,hc⟩ := lower_cost ha (hj i) hw ht heq hz
  refine step i hi (J i).r ?_ hc
  intro k hk
  obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
  have hlt : (J i).x < (J k).x := lt_of_le_of_ne (hmin k hks) (hx.ne hki.symm)
  have hl := ordered_jumps ha (hj i) (hj k) hlt
  exact (fraction_low (hj k).1 (hr.trans hl) x).trans (fraction_low (hj k).1 hl x).symm

#print axioms point
end MainPaper.Cross
