import SourceSplit

/-! Proof that the executable loop in Grid.arm constructs its two
discount arrays and the complete signed wing sum. -/
namespace AppendixC.Source.Split
open Grid

def nodeMass (t : Rows) (i j : ℕ) : ℤ := mu t (4*center i+j)
def nodeCap (t : Rows) (i n j : ℕ) := if j ≤ 320 then cap t i n j else high
def wingPrice (r : ℤ) (j : ℕ) :=
  let y := max 0 (2*r-9*(j:ℤ))
  low+2000000000*y*y/12960000
def wingTerm (t : Rows) (i n j : ℕ) :=
  (low - min (nodeCap t i n j) (wingPrice (radius n) j)) * nodeMass t i j
def discTerm (t : Rows) (i n j : ℕ) :=
  (high - nodeCap t i n j) * nodeMass t i j
def discAt (t : Rows) (i n b : ℕ) := ∑ j ∈ Finset.Ico 1 (b+1), discTerm t i n j
def wingAt (t : Rows) (i n b : ℕ) := ∑ j ∈ Finset.Ico 1 (b+1), wingTerm t i n j

abbrev State := Row × Row × ℤ × ℤ
def step (t : Rows) (i n j : ℕ) (s : State) : State :=
  let u := s.2.2.1 + wingTerm t i n j
  let v := s.2.2.2 + discTerm t i n j
  if j ≤ 320 then (s.1.push (nodeCap t i n j),s.2.1.push v,u,v)
  else (s.1,s.2.1,u,s.2.2.2)
def run (t : Rows) (i n k : ℕ) : State :=
  (List.range' 1 k).foldl (fun s j => step t i n j s) (#[cap t i n 0],#[0],0,0)

private lemma yield_ite (p : Prop) [Decidable p] (x y : State) :
    (if p then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep State)) =
      pure (ForInStep.yield (if p then x else y)) := by split <;> rfl

lemma arm_eq (t : Rows) (i n : ℕ) : arm t i n =
    let s := run t i n 400
    ⟨weight t i n,radius n,cap t i n 0 * mu t (4*center i) - charge t i n,
      s.2.2.1,s.1,s.2.1⟩ := by
  unfold arm
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',yield_ite,List.forIn_pure_yield_eq_foldl]
  simp only [pure_bind, Id.run_pure,run,step,nodeCap,wingTerm,discTerm,nodeMass,wingPrice,
    show ([1:401] : Std.Legacy.Range).size = 400 by rfl]

lemma run_step (t : Rows) (i n k : ℕ) :
    run t i n (k+1) = step t i n (k+1) (run t i n k) := by
  unfold run
  rw [List.range'_concat,List.foldl_append,one_mul,add_comm 1 k]
  rfl

structure Inv (t : Rows) (i n k : ℕ) (s : State) : Prop where
  psize : s.1.size = min k 320 + 1
  dsize : s.2.1.size = min k 320 + 1
  price : ∀ j ≤ min k 320, s.1[j]? = some (nodeCap t i n j)
  disc : ∀ j ≤ min k 320, s.2.1[j]? = some (discAt t i n j)
  wing : s.2.2.1 = wingAt t i n k
  last : s.2.2.2 = discAt t i n (min k 320)

lemma loop_inv (t : Rows) (i n k : ℕ) : Inv t i n k (run t i n k) := by
  induction k with
  | zero =>
    change Inv t i n 0 (#[cap t i n 0],#[0],0,0)
    constructor
    · rfl
    · rfl
    · intro j hj; have : j = 0 := by omega
      subst j; rfl
    · intro j hj; have : j = 0 := by omega
      subst j; simp [discAt]
    · simp [wingAt]
    · simp [discAt]
  | succ k ih =>
    rw [run_step]
    obtain ⟨hs,hd,hp,hc,hw,hl⟩ := ih
    have hh : wingAt t i n (k+1) = wingAt t i n k + wingTerm t i n (k+1) :=
      Finset.sum_Ico_succ_top (by omega) _
    have hh' : discAt t i n (k+1) = discAt t i n k + discTerm t i n (k+1) :=
      Finset.sum_Ico_succ_top (by omega) _
    unfold step
    by_cases hk : k+1 ≤ 320
    · rw [min_eq_left (show k ≤ 320 by omega)] at hs hd hp hc hl
      simp only [ite_eq_left hk]
      constructor
      · simp only [Array.size_push,hs,min_eq_left hk]
      · simp only [Array.size_push,hd,min_eq_left hk]
      · intro j hj
        rw [Array.getElem?_push,hs]
        by_cases he : j = k+1
        · subst j; simp
        · rw [ite_eq_right he]; exact hp _ (by omega)
      · intro j hj
        rw [Array.getElem?_push,hd]
        by_cases he : j = k+1
        · subst j; simp [hl,hh']
        · rw [ite_eq_right he]; exact hc _ (by omega)
      · exact (congrArg (· + wingTerm t i n (k+1)) hw).trans hh.symm
      · simp only [min_eq_left hk,hl,hh']
    · have he : min (k+1) 320 = min k 320 := by omega
      simp only [ite_eq_right hk]
      exact ⟨hs.trans (by rw [he]),hd.trans (by rw [he]),by rw [he]; exact hp,
        by rw [he]; exact hc,(congrArg (· + wingTerm t i n (k+1)) hw).trans hh.symm,
        hl.trans (by rw [he])⟩

lemma arm_price (t : Rows) (i n j : ℕ) (hj : j ≤ 320) :
    val (arm t i n).price j = nodeCap t i n j := by
  have hh := (loop_inv t i n 400).price j hj
  rw [arm_eq,val]
  simp only [min_eq_left hj,hh,Option.getD_some]

lemma arm_disc (t : Rows) (i n b : ℕ) (hb : b ≤ 320) :
    ((arm t i n).disc[b]?.getD 0) = discAt t i n b := by
  have hh := (loop_inv t i n 400).disc b hb
  rw [arm_eq]
  simp only [hh,Option.getD_some]

lemma arm_wing (t : Rows) (i n : ℕ) :
    (arm t i n).wing = wingAt t i n 400 := by
  simp only [arm_eq,(loop_inv t i n 400).wing]

lemma arm_radius (t : Rows) (i n : ℕ) : (arm t i n).r = radius n := by
  rw [arm_eq]

lemma cumulative_left (t : Rows) (i n w : ℕ) :
    Cumulative (arm t i n) w id (nodeMass t i) := by
  intro b hb hw
  rw [arm_disc t i n b hb]
  unfold discAt
  calc
    _ = ∑ j ∈ Finset.Ico 1 (b+1),
        (if id j ≤ b then high - val (arm t i n).price (id j) else 0) * nodeMass t i j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
      simp only [id_eq,ite_eq_left h,arm_price _ _ _ _ (h.trans hb),discTerm]
    _ = _ := by
      apply Finset.sum_subset
      · intro j hj; simp only [Finset.mem_Ico] at *; omega
      · intro j hj hnot
        simp only [Finset.mem_Ico] at hj hnot
        rw [ite_eq_right (show ¬ id j ≤ b by simp only [id_eq]; omega),zero_mul]

lemma sum_reflect (w : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ Finset.Ico 1 w, f j) = (∑ j ∈ Finset.Ico 1 w, f (w-j)) := by
  apply Finset.sum_bij (fun j _ => w-j)
  · intro a ha; simp only [Finset.mem_Ico] at *; omega
  · intro a ha b hb he; simp only [Finset.mem_Ico] at *; omega
  · intro a ha
    refine ⟨w-a,?_,?_⟩ <;> simp only [Finset.mem_Ico] at * <;> omega
  · intro a ha
    rw [Nat.sub_sub_self (Finset.mem_Ico.mp ha).2.le]

lemma reflect_mass (t : Rows) {i j k u : ℕ} (hk : i+j+k = 960) (hu : u ≤ 4*k) :
    nodeMass t j (4*k-u) = nodeMass t i u := by
  unfold nodeMass mu
  have he : 4 * center j + ((4*k-u:ℕ):ℤ) = -(4 * center i + (u:ℤ)) := by
    unfold center
    omega
  rw [he,Int.natAbs_neg]

lemma cumulative_right (t : Rows) (n : ℕ) {i j k : ℕ} (hk : i+j+k = 960) :
    Cumulative (arm t j n) (4*k) (fun u => 4*k-u) (nodeMass t i) := by
  intro b hb hw
  rw [cumulative_left t j n (4*k) b hb hw, sum_reflect]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [reflect_mass t hk (Finset.mem_Ico.mp hu).2.le]; rfl

/-- The high-gap arm formula with the actual arm construction, including
both indexed discount arrays, for every reflected pair of locations. -/
theorem high_arms (t : Rows) {i j k n m : ℕ}
    (hk : 72 ≤ k) (hs : i+j+k = 960)
    (hg : 18*((k:ℤ)+1) ≤ radius n+radius m+200)
    (hx : Good (arm t i n).price) (hy : Good (arm t j m).price) :
    source (arm t i n) (arm t j m) k (∑ u ∈ Finset.Ico 1 (4*k), nodeMass t i u) =
      ∑ u ∈ Finset.Ico 1 (4*k),
        min (val (arm t i n).price u) (val (arm t j m).price (4*k-u)) * nodeMass t i u := by
  apply high_source _ _ _ _ _ hk hx hy (cumulative_left _ _ _ _) (cumulative_right _ _ hs)
  rwa [arm_radius,arm_radius]

end AppendixC.Source.Split
