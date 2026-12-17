import Source

/-! Exact source grid and its tent functions on [-20,20]. -/
namespace AppendixC.Source

abbrev Node := {i : ℤ // i ∈ Finset.Icc (-1600) 1600}
noncomputable def tent (i : Node) (x : ℝ) : ℝ :=
  max (1 - |80*x - (i.val:ℝ)|) 0

lemma grid_cell {x : ℝ} (hx : x ∈ Set.Icc (-20:ℝ) 20) :
    ∃ i j : Node, j.val = i.val+1 ∧ (i.val:ℝ) ≤ 80*x ∧ 80*x ≤ (j.val:ℝ) := by
  let m := min ⌊80*x⌋ 1599
  have hm : -1600 ≤ m := le_min (Int.le_floor.mpr (by push_cast; linarith [hx.1]))
    (by norm_num)
  have hm' : m ≤ 1599 := min_le_right _ _
  refine ⟨⟨m,Finset.mem_Icc.mpr ⟨hm,by omega⟩⟩,
    ⟨m+1,Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,rfl,?_,?_⟩
  · exact le_trans (Int.cast_le.mpr (min_le_left _ _)) (Int.floor_le _)
  · change 80*x ≤ ((m+1:ℤ):ℝ)
    unfold m
    rcases le_total ⌊80*x⌋ (1599:ℤ) with h|h
    · rw [min_eq_left h,Int.cast_add,Int.cast_one]
      exact (Int.lt_floor_add_one _).le
    · rw [min_eq_right h]
      norm_num; linarith [hx.2]

lemma tent_split {x : ℝ} {i j : Node} (he : j.val = i.val+1)
    (hl : (i.val:ℝ) ≤ 80*x) (hr : 80*x ≤ (j.val:ℝ)) (k : Node) :
    tent k x = (if i = k then (j.val:ℝ)-80*x else 0) +
      (if j = k then 80*x-(i.val:ℝ) else 0) := by
  have h : (j.val:ℝ) = (i.val:ℝ)+1 := by exact_mod_cast he
  have hne : i ≠ j := by intro hij; subst j; omega
  unfold tent
  by_cases h1 : i = k
  · subst k
    rw [ite_eq_left rfl,ite_eq_right hne.symm,abs_of_nonneg (sub_nonneg.mpr hl)]
    rw [max_eq_left (by linarith)]; ring_nf; linarith
  by_cases h2 : j = k
  · subst k
    rw [ite_eq_right h1,ite_eq_left rfl,abs_of_nonpos (sub_nonpos.mpr hr)]
    rw [max_eq_left (by linarith)]; ring_nf; linarith
  rw [ite_eq_right h1,ite_eq_right h2,add_zero]
  have hi : i.val ≠ k.val := fun h' => h1 (Subtype.ext h')
  have hj : j.val ≠ k.val := fun h' => h2 (Subtype.ext h')
  apply max_eq_right
  rcases (show k.val+1 ≤ i.val ∨ j.val+1 ≤ k.val by omega) with hs|hs
  · have hh : (k.val:ℝ)+1 ≤ i.val := by exact_mod_cast hs
    linarith [le_abs_self (80*x-(k.val:ℝ))]
  · have hh : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast hs
    linarith [neg_le_abs (80*x-(k.val:ℝ))]

lemma tent_sum {x : ℝ} {i j : Node} (he : j.val = i.val+1)
    (hl : (i.val:ℝ) ≤ 80*x) (hr : 80*x ≤ (j.val:ℝ)) (f : Node → ℝ) :
    (∑ k, tent k x * f k) =
      ((j.val:ℝ)-80*x)*f i + (80*x-(i.val:ℝ))*f j := by
  simp only [tent_split he hl hr,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
  rw [Fintype.sum_ite_eq i (fun k => ((j.val:ℝ)-80*x)*f k),
      Fintype.sum_ite_eq j (fun k => (80*x-(i.val:ℝ))*f k)]

/-- The 3201 actual tent weights form a probability vector. Their signed
source displacements are centered and have range at most 1/80. -/
theorem hat_law {x : ℝ} (hx : x ∈ Set.Icc (-20:ℝ) 20) :
    ∃ q : Law Node, q.w = (fun i => tent i x) ∧
      Cell q (1/80) (fun i => (i.val:ℝ)/80 - x) := by
  obtain ⟨i,j,he,hl,hr⟩ := grid_cell hx
  have h : (j.val:ℝ) = (i.val:ℝ)+1 := by exact_mod_cast he
  have ht : ∑ k, tent k x = 1 := by
    have hs := tent_sum he hl hr (fun _ => 1)
    simp only [mul_one] at hs
    linarith only [hs,h]
  let q : Law Node := ⟨fun k => tent k x,fun _ => le_max_right _ _,ht⟩
  refine ⟨q, rfl, ?_, (i.val:ℝ)/80-x, (j.val:ℝ)/80-x, by linarith, by linarith, ?_⟩
  · exact (tent_sum he hl hr (fun k => (k.val:ℝ)/80-x)).trans (by ring)
  · intro k hk
    change 0 < tent k x at hk
    rw [tent_split he hl hr] at hk
    by_cases hi : i = k
    · subst k; constructor <;> linarith
    by_cases hj : j = k
    · subst k; constructor <;> linarith
    simp [hi,hj] at hk

end AppendixC.Source
