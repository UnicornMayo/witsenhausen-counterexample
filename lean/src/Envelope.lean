import Cover
import SourceLocal
import MeshSupport

namespace AppendixC.Source.Layout
open Grid Split Finset
set_option maxHeartbeats 650000
noncomputable section

def z (a : V) := (center a.1.val:ℝ)/20
def rad (a : V) := (radius a.2.val:ℝ)/360
def coord (u : ℕ) := ((u:ℝ)-1920)/80
def price (v : ℤ) := (v:ℝ)/2000000000

theorem price_mono {x y : ℤ} (h : x ≤ y) : price x ≤ price y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
theorem near [Grid.Receipts] : Near := by
  intro a u hu
  have hh := local_cap a.1 a.2 u
  have hl : (u:ℝ) ≤ 31 := by exact_mod_cast hu
  have hs : (u:ℝ)^2 ≤ 31^2 := pow_le_pow_left₀ (by positivity) hl _
  have h : (nodeCap inputs a.1.val a.2.val u:ℝ) ≤ 680000000 := by linarith only [hs,hh]
  exact_mod_cast h
theorem plus {a : V} {u : ℕ} (h : pos a ≤ u) :
    coord u - z a = ((u-pos a:ℕ):ℝ)/80 := by
  rw [Nat.cast_sub h]
  unfold coord z center pos
  push_cast
  ring
theorem minus {a : V} {u : ℕ} (h : u ≤ pos a) :
    coord u - z a = -(((pos a-u:ℕ):ℝ)/80) := by
  rw [Nat.cast_sub h]
  unfold coord z center pos
  push_cast
  ring

theorem rad_bound (a : V) : 3.6 ≤ rad a := by
  have h : (1304:ℝ) ≤ (radius a.2.val:ℝ) := by exact_mod_cast (radii a.2).1
  unfold rad
  linarith
theorem coord_addr (i : Node) : coord (addr i) = (i.val:ℝ)/80 := by
  have h := Finset.mem_Icc.mp i.property
  unfold coord addr
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

theorem capBound [Grid.Receipts] (a : V) (u : ℕ) :
    price (loc a u) ≤ Book.siteCap (z a) (coord u) := by
  unfold loc Book.siteCap
  split
  next h => rw [plus h]; exact local_cap _ _ _
  next h => rw [minus (not_le.mp h).le,neg_sq]; exact local_cap (mirror a).1 a.2 _

theorem trialBound [Grid.Receipts] (a : V) (u : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hT : t ≤ Book.extent (decide (a.2.val<25))) :
    price (loc a u) ≤ Book.localTerm (decide (a.2.val<25)) (z a) (errMark a.2) t (coord u) := by
  simp only [Book.localTerm, Book.extent, decide_eq_true_eq] at hT ⊢
  rw [show (1.80:ℝ) = 1.8 by norm_num] at hT
  unfold loc
  split
  next h => rw [plus h]; exact local_right a.1 a.2 _ ht hT
  next h => rw [minus (not_le.mp h).le]; exact local_left a.1 a.2 _ ht hT

theorem high_limit {x r : ℝ} (h : 3.6 ≤ x) :
    0.48 ≤ 0.34 + (max x 0)^2/25 + (max r 0)^2/25 := by
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.6) (h.trans (le_max_left x 0)) 2
  linarith only [hh, sq_nonneg (max r 0)]

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : I → V} {E : Finset (I × I)} {i j : I} {f : ℕ → ℤ}

theorem every [Grid.Receipts] (path : Chain I univ E i j) (e : Legal v E) (hf : Fits v E i j f)
    {u : ℕ} (hu : u < 3841) (k : I) : f u ≤ loc (v k) u := by
  by_cases hl : u ≤ pos (v j)
  · exact all_sites near path e hf.1 hl k (mem_univ _)
  have hv : f u ≤ loc (v j) u := by
    rw [hf.2 u (by omega) hu, loc, ite_eq_left (by omega)]
    exact min_le_left _ _
  have ord : ∀ {s : Finset I} {E : Finset (I × I)} {i j : I}, Chain I s E i j →
      Legal v E → k ∈ s → k = j ∨ pos (v k)+288 ≤ pos (v j) := by
    intro s E i j H e' hk
    cases H with
    | first => exact .inl (mem_singleton.mp hk)
    | @step s0 E0 i0 j0 j1 pr _ _ =>
      rcases mem_insert.mp hk with h|h
      · exact .inl h
      right
      have hm := (limits pr (v:=v) (fun z hz => e' z (mem_insert_of_mem hz))).2.1 k h
      have hh : pos (v j0)+288 ≤ pos (v j) := apart (e' (j0,j) (mem_insert_self _ _))
      omega
  rcases ord path e (mem_univ _) with rfl|hk
  · exact hv
  · exact hv.trans (to_right near hk (not_le.mp hl).le)

omit [DecidableEq I] in
theorem leftBound (hf : Fits v E i j f) (u : ℕ) (hc : price (f u) ≤ 0.48) :
    price (f u) ≤ Book.leftWing (z (v i)-rad (v i)) (coord u) := by
  unfold Book.leftWing
  by_cases h : u < pos (v i)
  · rw [hf.1.1 _ h]
    have hx := minus h.le
    rw [show coord u - (z (v i)-rad (v i)) =
        rad (v i) - ((pos (v i)-u:ℕ):ℝ)/80 by linarith only [hx]]
    exact (price_mono (min_le_right _ _)).trans (real_wing _ _)
  · have hx := plus (not_lt.mp h)
    have hn : 0 ≤ ((u-pos (v i):ℕ):ℝ)/80 := by positivity
    have hr := rad_bound (v i)
    have hh := high_limit (r:=0) (x := coord u - (z (v i)-rad (v i))) (by linarith)
    exact hc.trans (by simpa using hh)

omit [DecidableEq I] in
theorem rightBound (hf : Fits v E i j f) {u : ℕ} (hu : u < 3841) (hc : price (f u) ≤ 0.48) :
    price (f u) ≤ Book.rightWing (z (v j)+rad (v j)) (coord u) := by
  unfold Book.rightWing
  by_cases h : pos (v j) < u
  · rw [hf.2 _ h hu]
    have hx := plus h.le
    rw [show z (v j)+rad (v j) - coord u =
        rad (v j) - ((u-pos (v j):ℕ):ℝ)/80 by linarith only [hx]]
    exact (price_mono (min_le_right _ _)).trans (real_wing _ _)
  · have hx := minus (not_lt.mp h)
    have hn : 0 ≤ ((pos (v j)-u:ℕ):ℝ)/80 := by positivity
    have hr := rad_bound (v j)
    have hh := high_limit (r:=0) (x := z (v j)+rad (v j)-coord u) (by linarith)
    exact hc.trans (by simpa using hh)

omit [DecidableEq I] in
theorem gapBound (hf : Fits v E i j f) (he : Legal v E) (u : ℕ) (hc : price (f u) ≤ 0.48)
    (e : I × I) (mem : e ∈ E)
    (hl : radius (v e.1).2.val + radius (v e.2).2.val + 200 <
          18*((sep (v e.1) (mirror (v e.2)):ℤ)+1) ∨ 200 ≤ sep (v e.1) (mirror (v e.2))) :
    price (f u) ≤ Book.distanceTerm (z (v e.1) + rad (v e.1))
      (z (v e.2) - rad (v e.2)) (coord u) := by
  let a := v e.1
  let b := v e.2
  unfold Book.distanceTerm
  by_cases h : u ≤ pos a
  · apply hc.trans
    apply high_limit
    have h0 := minus h
    have hn : 0 ≤ ((pos a-u:ℕ):ℝ)/80 := by positivity
    linarith only [h0, hn, rad_bound a]
  by_cases k : pos b ≤ u
  · apply hc.trans
    rw [add_right_comm]
    apply high_limit
    have h0 := plus k
    have hn : 0 ≤ ((u-pos b:ℕ):ℝ)/80 := by positivity
    linarith only [h0, hn, rad_bound b]
  have eq : pos b = 4*sep a (mirror b)+pos a := (distance (he e mem)).2
  have hn : ¬(sep a (mirror b) < 200 ∧
    18*((sep a (mirror b):ℤ)+1) ≤ radius a.2.val+radius (mirror b).2.val+200) := by
    change radius a.2.val + radius b.2.val + 200 < 18*((sep a (mirror b):ℤ)+1) ∨
      200 ≤ sep a (mirror b) at hl
    change ¬(sep a (mirror b)<200 ∧
      18*((sep a (mirror b):ℤ)+1) ≤ radius a.2.val+radius b.2.val+200)
    omega
  have hi : f u ≤ wingPrice (radius a.2.val) (u-pos a) +
      wingPrice (radius b.2.val) (pos b-u) - low := by
    rw [hf.1.2.2 e mem u (not_le.mp h) (not_le.mp k)]
    change gapPrice inputs a.1.val (mirror b).1.val a.2.val (mirror b).2.val
      (sep a (mirror b)) (u-pos a) ≤ _
    rw [gapPrice, ite_eq_right hn, intervalPrice,
      show 4*sep a (mirror b)-(u-pos a) = pos b-u by omega]
    exact min_le_right _ _
  have ha := plus (not_le.mp h).le
  have hb := minus (not_le.mp k).le
  rw [show z (v e.1)+rad (v e.1)-coord u = rad a - ((u-pos a:ℕ):ℝ)/80 by linarith only [ha],
      show coord u-(z (v e.2)-rad (v e.2)) = rad b - ((pos b-u:ℕ):ℝ)/80 by linarith only [hb]]
  apply (price_mono hi).trans
  unfold price rad low
  push_cast
  linarith only [real_wing (radius a.2.val) (u-pos a), real_wing (radius b.2.val) (pos b-u)]

end
end AppendixC.Source.Layout

namespace AppendixC.Source.Layout
open Grid Split Finset
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I] [DecidableEq I] (B : Book I) {i j : I}

omit [DecidableEq I] in
theorem point_z (o : B.Outcome) (a : I) : B.drawnZ o a = z (B.vertex o a) := by
  unfold z Book.drawnZ Book.vertex
  rw [GridSite.v_center]

theorem envelope [Grid.Receipts] (path : Chain I univ B.edges i j) {f : B.Outcome → ℕ → ℤ}
    (hf : ∀ o, Fits (B.vertex o) B.edges i j (f o)) :
    B.NodeEnvelope i j (fun o x => f o (addr x)) := by
  intro o g hg x
  have hx : addr x < 3841 := by
    have := Finset.mem_Icc.mp x.property
    unfold addr
    omega
  have he : Legal (B.vertex o) B.edges := B.allowed o
  have hl := every path he (hf o) hx
  have hh : price (f o (addr x)) ≤ 0.48 := by
    apply (price_mono ((hl i).trans (high_loc _ _))).trans
    norm_num [price,Grid.high]
  change price (f o (addr x)) ≤ g _
  rw [← coord_addr]
  cases hg with
  | cap => exact hh
  | site a =>
    rw [point_z]
    exact (price_mono (hl a)).trans (capBound _ _)
  | marked a t ht hT =>
    have hm : (B.A a).mask = decide ((B.vertex o a).2.val < 25) := (B.types a (o.2 a)).symm
    rw [hm] at hT
    rw [point_z, hm]
    exact (price_mono (hl a)).trans (trialBound _ _ ht hT)
  | left =>
    rw [point_z]
    exact leftBound (hf o) _ hh
  | right =>
    rw [point_z]
    exact rightBound (hf o) hx hh
  | gap e mem hl' =>
    rw [point_z,point_z]
    exact gapBound (hf o) he _ hh e mem hl'

#print axioms envelope
end AppendixC.Source.Layout
