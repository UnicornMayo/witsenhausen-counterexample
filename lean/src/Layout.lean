import TiltPath
import SourceActual
import SourceApplied

namespace AppendixC.Source.Layout
open Grid Finset Split
set_option maxHeartbeats 900000

def pos (a : V) := 4*a.1.val
def site (a : V) := nodeCap inputs a.1.val a.2.val 0
def wing (a : V) (u : ℕ) := exteriorPrice inputs a.1.val a.2.val u
def interior (a b : V) (u : ℕ) :=
  gapPrice inputs a.1.val (mirror b).1.val a.2.val (mirror b).2.val (sep a (mirror b)) u
def bill (a : V) := charge inputs a.1.val a.2.val
def start (a : V) := right (make inputs) (mirror a)
def stop (a : V) := right (make inputs) a
def base (a : V) := fee (make inputs) a + bill a
def joint (a b : V) := gapSource (make inputs) a (mirror b)

def Represents (f : ℕ → ℤ) (l r : ℕ) (c : ℤ) : Prop :=
  c = ∑ u ∈ Ico l r, globalMass inputs u * f u ∧
  ∀ u ∈ Ico l r, -20000000 ≤ f u

variable {f : ℕ → ℤ} {a b : V} {l m r : ℕ} {c d : ℤ}
theorem concat (p : Represents f l m c) (q : Represents f m r d) (h : l ≤ m) (k : m ≤ r) :
    Represents f l r (c+d) := by
  constructor
  · rw [p.1,q.1, Finset.sum_Ico_consecutive _ h k]
  · intro u hu
    simp only [mem_Ico] at hu
    by_cases hu' : u < m
    · exact p.2 u (mem_Ico.mpr (by omega))
    · exact q.2 u (mem_Ico.mpr (by omega))

theorem point [Grid.Receipts] (h : f (pos a) = site a) :
    Represents f (pos a) (pos a+1) (base a) := by
  have eq : globalMass inputs (pos a) = Split.nodeMass inputs a.1.val 0 := by
    unfold globalMass pos Split.nodeMass center
    congr 1
    omega
  constructor
  · simp [base,bill,fee_source,eq,h,site,mul_comm]
  · simpa [h,site] using (actual_floor a a 0).1

theorem rightEnd [Grid.Receipts] (h : ∀ u, pos a < u → u < 3841 → f u = wing a (u-pos a)) :
    Represents f (pos a+1) 3841 (stop a) := by
  constructor
  · unfold stop
    rw [actual_end]
    apply Finset.sum_bij (fun u _ => u+pos a)
    · intro u hu; simp only [mem_Ico,pos] at *; omega
    · intro i _ j _ hh; omega
    · intro u hu
      refine ⟨u-pos a,?_,?_⟩ <;> simp only [mem_Ico,pos] at * <;> omega
    · intro u hu
      have hu' : 1 ≤ u ∧ u < 3841-pos a := mem_Ico.mp hu
      rw [h _ (by omega) (by omega), Nat.add_sub_cancel, mul_comm]
      unfold wing globalMass Split.nodeMass center pos
      congr 2
      omega
  · intro u hu
    simp only [mem_Ico] at hu
    rw [h _ (by omega) (by omega)]
    exact (actual_floor a a _).2.1

theorem leftEnd [Grid.Receipts] (h : ∀ u, u < pos a → f u = wing (mirror a) (pos a-u)) :
    Represents f 0 (pos a) (start a) := by
  have eq : 3841 - 4*(mirror a).1.val = pos a + 1 := by simp only [mirror,pos]; omega
  constructor
  · unfold start
    rw [actual_end,eq]
    apply Finset.sum_bij (fun u _ => pos a-u)
    · intro u hu; simp only [mem_Ico] at *; omega
    · intro i hi j hj hh; simp only [mem_Ico] at *; omega
    · intro u hu
      refine ⟨pos a-u,?_,?_⟩ <;> simp only [mem_Ico] at * <;> omega
    · intro u hu
      simp only [mem_Ico] at hu
      rw [h _ (by omega), Nat.sub_sub_self (by omega), mul_comm]
      have em : globalMass inputs (pos a-u) = Split.nodeMass inputs (mirror a).1.val u := by
        unfold globalMass Split.nodeMass center mirror pos mu at *
        rw [show ((4*a.1.val-u:ℕ):ℤ)-1920 = -(4*((↑(960-a.1.val:ℕ):ℤ)-480)+(u:ℤ)) by omega,
          Int.natAbs_neg]
      rw [em]
      rfl
  · intro u hu
    rw [h u (mem_Ico.mp hu).2]
    exact (actual_floor (mirror a) a _).2.1

theorem distance (e : ok a (mirror b)) : pos a+1 ≤ pos b ∧ pos b = 4*sep a (mirror b) + pos a :=
  by unfold pos; simp only [ok,sep,mirror] at *; omega

theorem middle [Grid.Receipts] (e : ok a (mirror b))
    (h : ∀ u, pos a < u → u < pos b → f u = interior a b (u-pos a)) :
    Represents f (pos a+1) (pos b) (joint a b) := by
  have hk : 72 ≤ sep a (mirror b) := by unfold ok at e; omega
  have he : joint a b = openSource inputs a (mirror b) := by
    have H := actual_gap a (mirror b) hk
    rw [gap_split] at H
    exact add_right_cancel H
  have eq := (distance e).2
  constructor
  · rw [he]
    unfold openSource
    apply Finset.sum_bij (fun u _ => u+pos a)
    · intro u hu; simp only [mem_Ico] at *; omega
    · intro i _ j _ hh; omega
    · intro u hu
      refine ⟨u-pos a,?_,?_⟩ <;> simp only [mem_Ico] at * <;> omega
    · intro u hu
      simp only [mem_Ico] at hu
      rw [h _ (by omega) (by omega),Nat.add_sub_cancel,mul_comm]
      unfold interior globalMass Split.nodeMass center pos
      congr 2
      omega
  · intro u hu
    simp only [mem_Ico] at hu
    rw [h _ (by omega) (by omega)]
    exact (actual_floor a (mirror b) _).2.2

variable {I : Type*} [DecidableEq I] {s : Finset I} {E : Finset (I × I)} {i j : I}
def Matches (v : I → V) (s : Finset I) (E : Finset (I × I)) (i : I) (f : ℕ → ℤ) :=
  (∀ u, u < pos (v i) → f u = wing (mirror (v i)) (pos (v i)-u)) ∧
  (∀ k ∈ s, f (pos (v k)) = site (v k)) ∧
  (∀ e ∈ E, ∀ u, pos (v e.1) < u → u < pos (v e.2) →
    f u = interior (v e.1) (v e.2) (u-pos (v e.1)))

def Fits (v : I → V) (E : Finset (I × I)) (i j : I) (f : ℕ → ℤ) [Fintype I] :=
  Matches v univ E i f ∧
    ∀ u, pos (v j) < u → u < 3841 → f u = wing (v j) (u-pos (v j))

theorem assembled [Grid.Receipts] (v : I → V) (path : Chain I s E i j)
    (e : ∀ z ∈ E, ok (v z.1) (mirror (v z.2))) (h : Matches v s E i f) :
    Represents f 0 (pos (v j)+1)
      (start (v i) + ∑ k ∈ s, base (v k) + ∑ z ∈ E, joint (v z.1) (v z.2)) := by
  induction path with
  | first i =>
    simpa using concat (leftEnd h.1) (point (h.2.1 i (mem_singleton_self _))) (by omega) (by omega)
  | @step s E a i j _ hj hn ih =>
    have prev := ih (fun z hz => e z (mem_insert_of_mem hz))
      ⟨h.1,fun k hk => h.2.1 k (mem_insert_of_mem hk),fun z hz => h.2.2 z (mem_insert_of_mem hz)⟩
    have edge : ok (v i) (mirror (v j)) := e (i,j) (mem_insert_self _ _)
    have m := middle edge (h.2.2 (i,j) (mem_insert_self _ _))
    have last := point (h.2.1 j (mem_insert_self _ _))
    rw [sum_insert hj, sum_insert hn]
    convert concat (concat prev m (by omega) (distance edge).1) last (by omega) (by omega) using 1
    ring

def addr (i : Node) : ℕ := (i.val+1920).toNat

theorem padded [Grid.Receipts] (f : ℕ → ℤ) :
    (∑ u ∈ Ico 0 3841, globalMass inputs u*f u) =
    ∑ i : Node, Source.nodeMass inputs i * f (addr i) := by
  have h0 : (∑ u ∈ Ico 320 3521, globalMass inputs u * f u) =
        ∑ u ∈ Ico 0 3841, globalMass inputs u * f u := by
    apply sum_subset
    · intro u hu; simp only [mem_Ico] at *; omega
    · intro u hu hn
      simp only [mem_Ico] at hu hn
      unfold globalMass
      rw [pad_zero Grid.Receipts.source_length (by omega),zero_mul]
  rw [← h0]
  symm
  apply sum_bij (fun i _ => addr i)
  · intro i _
    have := Finset.mem_Icc.mp i.property
    simp only [mem_Ico,addr]; omega
  · intro i _ j _ h
    have := Finset.mem_Icc.mp i.property
    have := Finset.mem_Icc.mp j.property
    apply Subtype.ext
    unfold addr at h; omega
  · intro u hu
    simp only [mem_Ico] at hu
    refine ⟨⟨(u:ℤ)-1920,mem_Icc.mpr (by omega)⟩,mem_univ _,?_⟩
    simp [addr]
  · intro i _
    have := Finset.mem_Icc.mp i.property
    dsimp only [globalMass,Source.nodeMass]
    rw [show (addr i : ℤ) - 1920 = i.val by unfold addr; omega]

variable [Fintype I] (B : Book I)

theorem whole [Grid.Receipts] {o : B.Outcome} (h : Chain I univ B.edges i j)
    (hf : Fits (B.vertex o) B.edges i j f) :
    B.sourceOnly inputs i j o = ∑ x : Node, Source.nodeMass inputs x * f (addr x) ∧
      ∀ x : Node, -20000000 ≤ f (addr x) := by
  have h0 : pos (B.vertex o j)+1 ≤ 3841 := by unfold pos; omega
  have H := concat (assembled (B.vertex o) h (B.allowed o) hf.1) (rightEnd hf.2)
    (Nat.zero_le _) h0
  constructor
  · rw [← padded, ← H.1]
    unfold Book.sourceOnly Book.leftRight Book.bill base bill joint start stop
    ring
  · intro x
    have := Finset.mem_Icc.mp x.property
    exact H.2 _ (mem_Ico.mpr (by unfold addr; omega))

end AppendixC.Source.Layout
