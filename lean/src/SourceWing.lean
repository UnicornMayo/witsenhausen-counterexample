import SourceArm

/-!
The low rule and disjoint wings in Grid.source. The integer distance
price has the same downward rounding as the one-sided prices.
-/
namespace AppendixC.Source.Split
open Grid

def Outside (t : Rows) (i n : ℕ) : Prop :=
  ∀ u : ℕ, 280 ≤ u → low ≤ nodeCap t i n u

lemma radii (n : Mark) : 1304 ≤ radius n.val ∧ radius n.val ≤ 1800 := by
  have h : ∀ m : Fin 38, 1304 ≤ radius m.val ∧ radius m.val ≤ 1800 := by decide
  exact h n

lemma wing_zero (t : Rows) (i : ℕ) (n : Mark) {u : ℕ} (hu : 400 ≤ u) :
    wingTerm t i n.val u = 0 := by
  have hh := (radii n).2
  have hz : 2*radius n.val - 9*(u:ℤ) ≤ 0 := by omega
  simp only [wingTerm,nodeCap,ite_eq_right (show ¬ u ≤ 320 by omega),wingPrice,
    max_eq_left hz, mul_zero,Int.zero_ediv,add_zero]
  rw [min_eq_right (show low ≤ high by decide),sub_self,zero_mul]

lemma wing_extend (t : Rows) (i : ℕ) (n : Mark) (w : ℕ) (hw : 401 ≤ w) :
    (arm t i n.val).wing = ∑ u ∈ Finset.Ico 1 w, wingTerm t i n.val u := by
  rw [arm_wing]
  unfold wingAt
  refine Finset.sum_subset ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  · intro j hj hnot
    simp only [Finset.mem_Ico] at hj hnot
    exact wing_zero t i n (by omega)

lemma wing_cap_low (r : ℤ) (u : ℕ) : low ≤ wingPrice r u := by
  unfold wingPrice
  have hp := le_max_left 0 (2*r-9*(u:ℤ))
  exact le_add_of_nonneg_right (Int.ediv_nonneg (by positivity) (by decide))

lemma wing_cap_zero (r : ℤ) (u : ℕ) (h : 2*r ≤ 9*(u:ℤ)) : wingPrice r u = low := by
  simp [wingPrice,max_eq_left (sub_nonpos.mpr h)]

lemma disjoint {r s : ℤ} {k u v : ℕ} (hr : 1304 ≤ r ∧ r ≤ 1800)
    (hs : 1304 ≤ s ∧ s ≤ 1800) (hk : u + v = 4*k)
    (h : r+s+200 < 18*((k:ℤ)+1) ∨ 200 ≤ k) :
    (2*r ≤ 9*(u:ℤ) ∧ 280 ≤ u ∧ 320 < u) ∨
    (2*s ≤ 9*(v:ℤ) ∧ 280 ≤ v ∧ 320 < v) ∨
    (2*r ≤ 9*(u:ℤ) ∧ 280 ≤ u ∧ 2*s ≤ 9*(v:ℤ) ∧ 280 ≤ v) := by
  omega

/-- Split an interval comparison exactly when one arm is inactive.
Both the integer sum and the downward rounding are preserved. -/
lemma low_node {r s a b : ℤ} {k u v : ℕ} (hr : 1304 ≤ r ∧ r ≤ 1800)
    (hs : 1304 ≤ s ∧ s ≤ 1800) (hk : u + v = 4*k)
    (h : r+s+200 < 18*((k:ℤ)+1) ∨ 200 ≤ k)
    (ha : a ≤ high) (hb : b ≤ high)
    (ha' : 280 ≤ u → low ≤ a) (hb' : 280 ≤ v → low ≤ b)
    (ha'' : 320 < u → a = high) (hb'' : 320 < v → b = high) :
    low - (low-min a (wingPrice r u)) - (low-min b (wingPrice s v)) =
    min (min a b) (wingPrice r u + wingPrice s v - low) := by
  rcases disjoint hr hs hk h with h1|h2|h3
  · rw [wing_cap_zero _ _ h1.1,min_eq_right (ha' h1.2.1),
      min_eq_right (show b ≤ a by rw [ha'' h1.2.2]; exact hb),add_comm low,add_sub_cancel_right]
    ring
  · rw [wing_cap_zero _ _ h2.1,min_eq_right (hb' h2.2.1),
      min_eq_left (show a ≤ b by rw [hb'' h2.2.2]; exact ha),add_sub_cancel_right]
    ring

  · have hmin := le_min (ha' h3.2.1) (hb' h3.2.2.2)
    rw [wing_cap_zero _ _ h3.1,wing_cap_zero _ _ h3.2.2.1,
      min_eq_right (ha' h3.2.1),min_eq_right (hb' h3.2.2.2),
      add_sub_cancel_right,min_eq_right hmin]
    ring

def intervalPrice (t : Rows) (i j n m k u : ℕ) : ℤ :=
  min (min (nodeCap t i n u) (nodeCap t j m (4*k-u)))
    (wingPrice (radius n) u + wingPrice (radius m) (4*k-u) - low)

lemma node_le_high (t : Rows) (i n u : ℕ) : nodeCap t i n u ≤ high := by
  unfold nodeCap; split
  · exact min_le_left _ _
  · exact le_rfl

lemma low_sum (t : Rows) (i j k : ℕ) (n m : Mark)
    (hs : i+j+k = 960)
    (hg : radius n.val+radius m.val+200 < 18*((k:ℤ)+1) ∨ 200 ≤ k)
    (hx : Outside t i n.val) (hy : Outside t j m.val) :
    low * (∑ u ∈ Finset.Ico 1 (4*k), nodeMass t i u) -
      (arm t i n.val).wing - (arm t j m.val).wing =
    ∑ u ∈ Finset.Ico 1 (4*k), intervalPrice t i j n.val m.val k u * nodeMass t i u := by
  have hw : 401 ≤ 4*k := by
    have := radii n; have := radii m; omega
  rw [wing_extend t i n _ hw,wing_extend t j m _ hw,sum_reflect _ (wingTerm t j m.val),
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := (Finset.mem_Ico.mp hu).2.le
  unfold wingTerm intervalPrice
  rw [reflect_mass t hs hu',← sub_mul,← sub_mul]
  apply congrArg (· * nodeMass t i u)
  refine low_node (radii n) (radii m) (by omega) hg (node_le_high _ _ _ _)
    (node_le_high _ _ _ _) (hx u) (hy _) ?_ ?_
  all_goals intro hh; exact ite_eq_right (not_le.mpr hh)

theorem low_arms (t : Rows) (i j k : ℕ) (n m : Mark)
    (hs : i+j+k = 960)
    (hg : radius n.val+radius m.val+200 < 18*((k:ℤ)+1))
    (hx : Outside t i n.val) (hy : Outside t j m.val) :
    source (arm t i n.val) (arm t j m.val) k (∑ u ∈ Finset.Ico 1 (4*k), nodeMass t i u) =
    ∑ u ∈ Finset.Ico 1 (4*k), intervalPrice t i j n.val m.val k u * nodeMass t i u := by
  unfold source
  rw [arm_radius,arm_radius,ite_eq_left hg]
  exact low_sum t i j k n m hs (Or.inl hg) hx hy

end AppendixC.Source.Split
