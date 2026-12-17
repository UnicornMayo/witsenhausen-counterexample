import MCarryBase

/-! The chain identity on each compact rank interval. The two minimizing
inequalities and the integral lie between the same endpoint sums. Induct
on the number of increments of size ε needed to span the range of Q.
Only Q must be continuous, so this argument includes all jumps of T. -/

namespace MainPaper.Carry
open MeasureTheory Set Filter Topology
set_option maxHeartbeats 1500000

private theorem inside {p q : ℝ} (hp : p ∈ U) (hq : q ∈ U) : Icc p q ⊆ U :=
  fun _ hx ↦ ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩

variable (m : Measure ℝ) {T Q F : ℝ → ℝ}
  (hm : MonotoneOn T U) (hQ : ContinuousOn Q U) (hmono : MonotoneOn Q U)
  (hmass : ∀ {p q}, p ∈ U → q ∈ U → p ≤ q → m.real (Ioc p q) = T q - T p)
  (hfin : ∀ {p q}, p ∈ U → q ∈ U → m (Ioc p q) ≠ ⊤)
  (a : ℝ) (ha : 0 < a)
  (hmin : ∀ u ∈ U, ∀ t, F (T u) - 2*a*Q u*T u ≤ F t - 2*a*Q u*t)

include hQ hfin in
theorem chain_integrable {p q : ℝ} (hp : p ∈ U) (hq : q ∈ U) : IntegrableOn Q (Ioc p q) m := by
  have hc := hQ.mono (inside hp hq)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi : IntegrableOn (fun _ ↦ C) (Ioc p q) m := integrableOn_const (hfin hp hq)
  apply Integrable.mono' hi ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC _ (Ioc_subset_Icc_self hx)

include hm hQ hmono hmass hfin ha hmin

private theorem chain_small {p q ε : ℝ} (hp : p ∈ U) (hq : q ∈ U) (hle : p ≤ q)
    (hε : Q q - Q p ≤ ε) :
    |F (T q) - F (T p) - 2*a*(∫ x in Ioc p q, Q x ∂m)| ≤ 2*a*ε*(T q - T p) := by
  have hi := chain_integrable m hQ hfin hp hq
  have hl := setIntegral_mono_on (integrableOn_const (C := Q p) (hfin hp hq)) hi
    measurableSet_Ioc (fun _ hx ↦ hmono hp (inside hp hq (Ioc_subset_Icc_self hx)) hx.1.le)
  have hr := setIntegral_mono_on hi (integrableOn_const (C := Q q) (hfin hp hq))
    measurableSet_Ioc (fun _ hx ↦ hmono (inside hp hq (Ioc_subset_Icc_self hx)) hq hx.2)
  rw [setIntegral_const, smul_eq_mul, hmass hp hq hle] at hl hr
  have hpos : 0 ≤ 2*a := mul_nonneg (by norm_num) ha.le
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hε (sub_nonneg.mpr (hm hp hq hle))) hpos
  rw [abs_le]
  constructor
  · linarith only [hmin p hp (T q), mul_le_mul_of_nonneg_left hr hpos, hb]
  · linarith only [hmin q hq (T p), mul_le_mul_of_nonneg_left hl hpos, hb]

private theorem chain_finite {ε : ℝ} (hε : 0 < ε) {p q : ℝ}
    (hp : p ∈ U) (hq : q ∈ U) (hle : p ≤ q) (n : ℕ) (hn : Q q - Q p ≤ n*ε) :
    |F (T q) - F (T p) - 2*a*(∫ x in Ioc p q, Q x ∂m)| ≤ 2*a*ε*(T q - T p) := by
  induction n generalizing p with
  | zero =>
    apply chain_small m hm hQ hmono hmass hfin a ha hmin hp hq hle
    simpa using hn.trans (show (↑(0 : ℕ) : ℝ) * ε ≤ ε by simpa using hε.le)
  | succ n ih =>
    by_cases h : Q q - Q p ≤ ε
    · exact chain_small m hm hQ hmono hmass hfin a ha hmin hp hq hle h
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc hle (hQ.mono (inside hp hq))
      (show Q p + ε ∈ Icc (Q p) (Q q) from ⟨le_add_of_nonneg_right hε.le,
        by linarith only [h]⟩)
    have hru := inside hp hq hr
    have hl := chain_small m hm hQ hmono hmass hfin a ha hmin hp hru hr.1
      (show Q r - Q p ≤ ε by rw [he,add_sub_cancel_left])
    rw [Nat.cast_succ] at hn
    have hu := ih hru hr.2 (by linarith only [he,hn])
    have hd : Disjoint (Ioc p r) (Ioc r q) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ hy.1.not_ge hx.2
    rw [← Ioc_union_Ioc_eq_Ioc hr.1 hr.2,
      setIntegral_union hd measurableSet_Ioc (chain_integrable m hQ hfin hp hru)
        (chain_integrable m hQ hfin hru hq)]
    rw [abs_le] at hl hu ⊢
    constructor
    · linarith only [hl.1, hu.1]
    · linarith only [hl.2, hu.2]

/-- The Stieltjes chain identity under the pointwise minimum condition. -/
theorem chain {p q : ℝ} (hp : p ∈ U) (hq : q ∈ U) (hle : p ≤ q) :
    F (T q) - F (T p) = 2*a*∫ x in Ioc p q, Q x ∂m := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have ht : Tendsto (fun ε : ℝ ↦ 2*a*ε*(T q - T p)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero, zero_mul] using
      ((continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).const_mul (2*a)).mul_const (T q-T p)
        |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨n,hn⟩ := exists_nat_gt ((Q q - Q p)/ε)
  exact chain_finite m hm hQ hmono hmass hfin a ha hmin hε hp hq hle n
    ((div_lt_iff₀ hε).mp hn).le

#check MainPaper.Carry.chain
#print axioms MainPaper.Carry.chain
end MainPaper.Carry
