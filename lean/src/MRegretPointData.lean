import MRegretBase

/-! The ordering and the exact length represented by the crossing fraction
in Theorem 4.9 follow from pairwise optimality alone. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory Set
set_option maxHeartbeats 1500000

variable {a : ℝ} {e : ℝ → ℝ} {x y w v : ℝ} {j k : Jump}

/-- Every minimizing action at a smaller state precedes every minimizing
action at a larger state. -/
theorem minimizing_order (ha : 0 < a) (hxy : x < y)
    (hw : ∀ s, cost a e x w ≤ cost a e x s)
    (hv : ∀ s, cost a e y v ≤ cost a e y s) : w ≤ v := by
  by_contra! h
  have hx := hw v
  have hy := hv w
  unfold cost at hx hy
  linarith only [hx,hy,mul_pos (mul_pos ha (sub_pos.mpr hxy)) (sub_pos.mpr h)]

theorem ordered_jumps (ha : 0 < a) (hj : j.Valid a e)
    (hk : k.Valid a e) (h : j.x < k.x) : j.r ≤ k.l :=
  minimizing_order ha h hj.2.2 hk.2.1

private theorem clip_zero {s d : ℝ} (hd : 0 < d) (hs : s ≤ 0) :
    max 0 (min 1 (s/d)) = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans ((div_le_iff₀ hd).mpr (by rwa [zero_mul]))

private theorem clip_one {s d : ℝ} (hd : 0 < d) (hs : d ≤ s) :
    max 0 (min 1 (s/d)) = 1 := by
  rw [min_eq_left ((one_le_div hd).mpr hs),max_eq_right zero_le_one]

theorem fraction_low (hj : j.l < j.r) (hv : v ≤ j.l) (x : ℝ) :
    j.frac x v = if x ≤ j.x then 0 else 1 := by
  unfold Jump.frac Jump.size
  rw [clip_zero (sub_pos.mpr hj) (sub_nonpos.mpr hv),
      clip_one (sub_pos.mpr hj) (sub_le_sub_left hv j.r)]

theorem fraction_high (hj : j.l < j.r) (hv : j.r ≤ v) (x : ℝ) :
    j.frac x v = if x ≤ j.x then 1 else 0 := by
  unfold Jump.frac Jump.size
  rw [clip_one (sub_pos.mpr hj) (by linarith only [hv] : j.r-j.l ≤ v-j.l),
      clip_zero (sub_pos.mpr hj) (sub_nonpos.mpr hv)]

private theorem clip_length {d s : ℝ} (hd : 0 < d) :
    max 0 (min 1 (s/d)) = max (min d s) 0 / d := by
  rw [← max_div_div_right hd.le,← min_div_div_right hd.le,div_self hd.ne',zero_div,max_comm]

/-- The geometric fraction is the length of the part of the jump interval
between the minimizing action and the proposed action, divided by jump size.
The response at the switch itself is chosen to be its lower action. -/
theorem fraction_length (ha : 0 < a) (hj : j.Valid a e)
    (hw : ∀ s, cost a e x w ≤ cost a e x s) (ht : x = j.x → w = j.l) (v : ℝ) :
    j.frac x v = volume.real (Icc j.l j.r ∩ uIcc w v) / j.size := by
  have hd := sub_pos.mpr hj.1
  by_cases hx : x ≤ j.x
  · have hwl : w ≤ j.l := hx.eq_or_lt.elim (fun h => (ht h).le)
      (fun h => minimizing_order ha h hw hj.2.1)
    rcases le_total v j.l with h | h
    · rw [fraction_low hj.1 h,ite_eq_left hx,uIcc,Icc_inter_Icc,Real.volume_real_Icc,
        max_eq_right (sub_nonpos.mpr ((inf_le_right.trans (sup_le hwl h)).trans le_sup_left)),
        zero_div]
    rw [Jump.frac,ite_eq_left hx,uIcc_of_le (hwl.trans h),Icc_inter_Icc,Real.volume_real_Icc,
      sup_eq_left.mpr hwl,Jump.size,clip_length hd]
    rcases le_total j.r v with hr|hr
    · rw [min_eq_left hr,min_eq_left (by linarith only [hr] : j.r-j.l ≤ v-j.l)]
    rw [min_eq_right hr,min_eq_right (by linarith only [hr] : v-j.l ≤ j.r-j.l)]
  have hrw : j.r ≤ w := minimizing_order ha (lt_of_not_ge hx) hj.2.2 hw
  rcases le_total j.r v with h|h
  · rw [fraction_high hj.1 h,ite_eq_right hx,uIcc,Icc_inter_Icc,Real.volume_real_Icc,
      max_eq_right (sub_nonpos.mpr ((inf_le_left.trans (le_inf hrw h)).trans le_sup_right)),
      zero_div]
  rw [Jump.frac,ite_eq_right hx,uIcc_of_ge (h.trans hrw),Icc_inter_Icc,Real.volume_real_Icc,
    inf_eq_left.mpr hrw,Jump.size,clip_length hd]
  rcases le_total j.l v with hl|hl
  · rw [max_eq_right hl,min_eq_right (by linarith only [hl] : j.r-v ≤ j.r-j.l)]
  rw [max_eq_left hl,min_eq_left (by linarith only [hl] : j.r-j.l ≤ j.r-v)]

#print axioms ordered_jumps
#print axioms fraction_length
end MainPaper.Cross
