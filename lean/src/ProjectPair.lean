import ProjectVerified
import VertexFacts
import SourceEnds

/-! A common horizontal level yields a separated lower bound for the
high-price branch of every open gap. On the low-price branch the two
endpoint expressions add up exactly. -/
namespace Project
open Grid Packed PackedNat AppendixC.Source.Split
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

lemma level_le_high {h : Nat} (hh : h ≤ 27) : level h ≤ high := by
  unfold level high low
  split <;> omega

lemma drop_eq {h : Nat} (h0 : h ≠ 0) (hh : h ≤ 27) :
    (dropAt h : Int) = high - level h := by
  rw [dropAt,level,ite_eq_right h0,high]
  omega

lemma clipped_lane {i n h u : Nat} (hn : n < 38) (hu : u < 400) :
    lane 64 (clipped i n h) u = lane 64 (discounts i n) u - dropAt h := by
  have hs : dropAt h < 2^(64-1) := by unfold dropAt; omega
  have hb (v : Nat) (hv : v < 400) :
      lane 64 (broadcast 64 400 (dropAt h)) v = dropAt h :=
    lane_broadcast (by decide) hv (by omega)
  have hp (v : Nat) (hv : v < 400) :
      lane 64 (pmax 64 400 (discounts i n) (broadcast 64 400 (dropAt h))) v =
        max (lane 64 (discounts i n) v) (lane 64 (broadcast 64 400 (dropAt h)) v) :=
    lane_pmax (by decide) hv (fun _ hq => (discount_le hn hq).trans_lt (by decide))
      (fun _ hq => by rw [hb _ hq]; exact hs)
  unfold clipped
  dsimp only
  rw [lane_sub hu (broadcast_lt (by decide) _ (by omega))
      (fun j hj => by rw [hp j hj]; exact le_max_right _ _),hp u hu,hb u hu]
  omega

def loss (i n h u : Nat) : Int :=
  max 0 (level h - nodeCap data i n u) * nodeMass data i u

lemma mass_nonnegative (i u : Nat) : 0 ≤ nodeMass data i u := by
  rw [nodeMass,mu,read]
  exact Int.natCast_nonneg _

lemma clipped_sum (v : V) {h : Nat} (hp : h ≠ 0) (hh : h ≤ 27) :
    (weighted v.1.val (clipped v.1.val v.2.val h) : Int) =
      ∑ u ∈ Finset.Ico 1 401, loss v.1.val v.2.val h u := by
  have hs (j : Nat) (hj : j < 400) :
      lane 64 (clipped v.1.val v.2.val h) j ≤ 980000000 := by
    rw [clipped_lane v.2.isLt hj]
    exact (Nat.sub_le _ _).trans (discount_le v.2.isLt hj)
  rw [weighted_formula v.1.isLt hs,Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hu := Finset.mem_range.mp hj
  rw [loss,Nat.add_comm 1 j,clipped_lane v.2.isLt hu]
  apply congrArg (· * nodeMass data v.1.val (j+1))
  have hd := discount_lane (i:=v.1.val) v.2.isLt hu
  have ht := drop_eq hp hh
  omega

/-- Extra offsets have nonnegative loss, and every offset above 320
has zero loss for the admitted levels. -/
lemma loss_bound (v : V) {h : Nat} (hh : h ≤ 27) (w : Nat) {b : Nat} (hb : 321 ≤ b) :
    (∑ u ∈ Finset.Ico 1 w, loss v.1.val v.2.val h u) ≤
      ∑ u ∈ Finset.Ico 1 b, loss v.1.val v.2.val h u := by
  by_cases hw : w ≤ b
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [Finset.mem_Ico] at *; omega
    · intro j _ _
      exact mul_nonneg (le_max_left _ _) (mass_nonnegative _ _)
  apply le_of_eq
  symm
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  · intro j hj hj'
    simp only [Finset.mem_Ico] at hj hj'
    rw [loss,nodeCap,ite_eq_right (by omega),
      max_eq_left (sub_nonpos.mpr (level_le_high hh)),zero_mul]

lemma local_high (H : SiteFacts) (v : V) {h : Nat} (hp : h ≠ 0) (hh : h ≤ 27) (w : Nat) :
    localV v.1.val v.2.val h ≤ pot hints v + level h * massRight data v.1.val -
      ∑ u ∈ Finset.Ico 1 w, loss v.1.val v.2.val h u := by
  rw [localV_eq v.1.isLt v.2.isLt hh,compute,ite_eq_right hp,pot_eq,
      mass_correct v.1.val (by omega)]
  by_cases ht : h = 27
  · subst h
    rw [ite_eq_left rfl,H.discs,arm_disc _ _ _ _ le_rfl,discAt]
    have hd (j : Nat) : discTerm data v.1.val v.2.val j = loss v.1.val v.2.val 27 j := by
      rw [discTerm,loss,show level 27 = high by decide,
          max_eq_right (sub_nonneg.mpr (node_le_high _ _ _ _))]
    simp_rw [hd]
    rw [show level 27 = high by decide]
    exact sub_le_sub_left (loss_bound v (h:=27) le_rfl w le_rfl) _
  rw [ite_eq_right ht,clipped_sum v hp hh]
  exact sub_le_sub_left (loss_bound v hh w (by decide)) _

lemma cap_bound (z p q : Int) : z - max 0 (z-p) - max 0 (z-q) ≤ min p q := by
  have h1 := le_max_left 0 (z-p)
  have h2 := le_max_left 0 (z-q)
  have h3 := le_max_right 0 (z-p)
  have h4 := le_max_right 0 (z-q)
  apply le_min <;> omega

lemma high_gap (a b : V) (h : Nat) (hk : 72 ≤ sep a b)
    (hg : 18*((sep a b : Int)+1) ≤ radius a.2.val+radius b.2.val+200) :
    level h * (massRight data a.1.val + massRight data b.1.val - total)
      - (∑ u ∈ Finset.Ico 1 (4*sep a b), loss a.1.val a.2.val h u)
      - (∑ u ∈ Finset.Ico 1 (4*sep a b), loss b.1.val b.2.val h u)
      ≤ part (make data) a b := by
  have hs : a.1.val + b.1.val + sep a b = 960 := by unfold sep at *; omega
  have hm := open_mass data hs (show 1 ≤ sep a b by omega) (mass_from_zero source_total)
  have hx := source_shape shape_check a.1 a.2
  have hy := source_shape shape_check b.1 b.2
  rw [part,data_mass,data_mass,dataV,dataV,hm,high_arms data hk hs hg hx.1 hy.1,
      Finset.mul_sum,sum_reflect _ (loss b.1.val b.2.val h),
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro u hu
  have hj := (Finset.mem_Ico.mp hu).2
  rw [loss,loss,reflect_mass data hs hj.le,cap_lookup (source_row shape_check a.1 a.2),
      cap_lookup (source_row shape_check b.1 b.2), ← sub_mul, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (cap_bound _ _ _) (mass_nonnegative _ _)

theorem localV_pair (H : Packed.SiteFacts) (a b : Grid.V) (h : Nat)
    (hk : 72 ≤ Grid.sep a b) (_hu : Grid.sep a b < 160) (hh : h ≤ 27)
    (hb : h = 0 ↔ 18*((Grid.sep a b : Int)+1) > Grid.radius a.2.val+Grid.radius b.2.val+200) :
    localV a.1.val a.2.val h + localV b.1.val b.2.val h - level h * Grid.total ≤
      Grid.pot Packed.hints a + Grid.pot Packed.hints b + Grid.part (Grid.make Packed.data) a b := by
  by_cases hz : h = 0
  · subst h
    have hg := hb.mp rfl
    rw [localV_eq a.1.isLt a.2.isLt hh,localV_eq b.1.isLt b.2.isLt hh,
      compute,compute,ite_eq_left rfl,ite_eq_left rfl,H.endpoints,H.endpoints,
      Grid.right,Grid.right,Grid.part,Grid.source,dataV,dataV,arm_radius,arm_radius,
      ite_eq_left hg,pot_eq,pot_eq,show level 0 = low by rfl]
    exact le_of_eq (by ring)
  have hg := high_gap a b h hk (le_of_not_gt (mt hb.mpr hz))
  have ha := local_high H a hz hh (4*sep a b)
  have hc := local_high H b hz hh (4*sep a b)
  rw [mul_sub,mul_add] at hg
  linarith only [hg,ha,hc]

#print axioms localV_pair
end Project
