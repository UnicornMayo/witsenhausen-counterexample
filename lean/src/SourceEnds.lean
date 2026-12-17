import SourceMass

/-! Exterior nodes, feet of arms, signed node floors, and padding. -/
namespace AppendixC.Source.Split
open Grid

lemma mass_from_zero {t : Rows} (h : massRight t 0 + mu t (-1920) = total) :
    totalMass t = total := by
  rw [mass_right] at h
  have hs := Finset.sum_Ico_consecutive (globalMass t)
    (show (0:ℕ) ≤ 1 by decide) (show 1 ≤ (3841:ℕ) by decide)
  unfold totalMass
  rw [← hs,add_comm]
  simpa [globalMass] using h

lemma pad_zero {t : Rows} (hl : (t[0]?.getD #[]).size ≤ 1601)
    {z : ℤ} (hz : 1601 ≤ z.natAbs) : mu t z = 0 := by
  unfold mu readAt
  rw [Array.getElem?_eq_none (hl.trans hz)]
  rfl

lemma mass_local (t : Rows) (i : Pos) :
    massRight t i.val = ∑ u ∈ Finset.Ico 1 (3841-4*i.val), nodeMass t i.val u := by
  rw [mass_right,show 3841 = (3841-4*i.val)+4*i.val by omega,add_comm (4*i.val) 1,
      ← Finset.sum_Ico_add (globalMass t) 1 (3841-4*i.val) (4*i.val)]
  rw [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold globalMass nodeMass center
  congr 1
  omega

lemma wing_local {t : Rows} (hl : (t[0]?.getD #[]).size ≤ 1601)
    (i : Pos) (n : Mark) :
    (arm t i.val n.val).wing =
      ∑ u ∈ Finset.Ico 1 (3841-4*i.val), wingTerm t i.val n.val u := by
  rw [wing_extend t i.val n (max 401 (3841-4*i.val)) (le_max_left _ _)]
  symm
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  · intro j hj hnot
    simp only [Finset.mem_Ico] at hj hnot
    unfold wingTerm nodeMass center
    rw [pad_zero hl (by omega),mul_zero]

def exteriorPrice (t : Rows) (i n u : ℕ) :=
  min (nodeCap t i n u) (wingPrice (radius n) u)

/-- Use the same formula on the left, with reflected position. -/
theorem end_source {t : Rows} (hl : (t[0]?.getD #[]).size ≤ 1601) (a : V) :
    right (make t) a =
      ∑ u ∈ Finset.Ico 1 (3841-4*a.1.val),
        exteriorPrice t a.1.val a.2.val u * nodeMass t a.1.val u := by
  unfold right
  rw [data_mass,dataV,mass_local,wing_local hl,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  unfold wingTerm exteriorPrice
  ring

theorem fee_source (t : Rows) (a : V) :
    fee (make t) a = nodeCap t a.1.val a.2.val 0 * nodeMass t a.1.val 0 -
      charge t a.1.val a.2.val := by
  unfold fee
  rw [dataV,arm_eq]
  simp only [nodeCap,nodeMass,Nat.cast_zero,add_zero]
  rfl

theorem floor_bounds {t : Rows} (h : sourceOK (make t) = true) (a b : V) (u : ℕ) :
    -20000000 ≤ nodeCap t a.1.val a.2.val 0 ∧
    -20000000 ≤ exteriorPrice t a.1.val a.2.val u ∧
    -20000000 ≤ gapPrice t a.1.val b.1.val a.2.val b.2.val (sep a b) u := by
  have ha := (source_shape h a.1 a.2).2.2
  have hb := (source_shape h b.1 b.2).2.2
  have hl : -20000000 ≤ low := by decide
  refine ⟨ha 0,le_min (ha u) (hl.trans (wing_cap_low _ _)),?_⟩
  unfold gapPrice intervalPrice
  split
  · exact le_min (ha _) (hb _)
  · refine le_min (le_min (ha _) (hb _)) ?_
    linarith only [hl,wing_cap_low (radius a.2.val) u,
      wing_cap_low (radius b.2.val) (4*sep a b-u)]

/-- Downward rounding of the squared distance price. -/
lemma real_wing (r : ℤ) (u : ℕ) :
    (wingPrice r u : ℝ) / 2000000000 ≤
      0.34 + (max ((r:ℝ)/360 - (u:ℝ)/80) 0)^2/25 := by
  let y := max 0 (2*r-9*(u:ℤ))
  have hh : (y:ℝ) = 720 * max ((r:ℝ)/360 - (u:ℝ)/80) 0 := by
    unfold y
    push_cast
    rw [max_comm,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 720),mul_zero]
    congr 1
    ring
  let q := 2000000000*y*y/12960000
  have hq : (q:ℝ)*12960000 ≤ 2000000000*(y:ℝ)*(y:ℝ) := by
    exact_mod_cast (Int.ediv_mul_le (2000000000*y*y) (by decide : (12960000:ℤ) ≠ 0))
  rw [hh] at hq
  change (((low+q:ℤ):ℝ)) / _ ≤ _
  unfold low
  push_cast
  linarith only [hq]

end AppendixC.Source.Split
