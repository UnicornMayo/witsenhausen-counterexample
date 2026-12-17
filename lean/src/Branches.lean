import Std
namespace Forest
structure Box where
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  l : Nat
  u : Nat
  r : Nat
  v : Nat
deriving DecidableEq,Repr

def field (w j : Nat) := Nat.land (Nat.shiftRight w (Nat.mul 10 j)) 1023
def decode (w : Nat) : Box :=
  ⟨field w 0, field w 1, field w 2, field w 3, field w 4, field w 5, field w 6, field w 7⟩

def first (B : Box) (axis : Nat) : Box :=
  if axis = 0 then {B with b := (B.a+B.b)/2}
  else if axis = 1 then {B with y := (B.x+B.y)/2}
  else if axis = 2 then {B with u := (B.l+B.u)/2}
  else {B with v := (B.r+B.v)/2}
def second (B : Box) (axis : Nat) : Box :=
  if axis = 0 then
    let i := (B.a+B.b)/2+1
    {B with a := i, y := min B.y (960-2*i)}
  else if axis = 1 then
    let k := (B.x+B.y)/2+1
    {B with x := k, b := min B.b ((960-k)/2)}
  else if axis = 2 then {B with l := (B.l+B.u)/2+1}
  else {B with r := (B.r+B.v)/2+1}

def Has (B : Box) (i k n m : Nat) : Prop :=
  B.a ≤ i ∧ i ≤ B.b ∧ B.x ≤ k ∧ k ≤ B.y ∧ B.l ≤ n ∧ n ≤ B.u ∧ B.r ≤ m ∧ m ≤ B.v

def Safe (f : Nat → Nat → Nat → Nat → Prop) (B : Box) :=
  ∀ i k n m, 2*i+k ≤ 960 → Has B i k n m → f i k n m

theorem partition {B : Box} {i k n m : Nat} (h : Has B i k n m) (ho : 2*i+k ≤ 960)
    (axis : Nat) : Has (first B axis) i k n m ∨ Has (second B axis) i k n m := by
  unfold first second
  split
  · simp only [Has] at *; omega
  · split
    · simp only [Has] at *; omega
    · split <;> simp only [Has] at * <;> omega

/-- Force packed numeral reduction once at each node. -/
def call (u : Nat) (f : Nat → α) : α :=
  Nat.casesOn (motive:=fun _ => α) u (f 0) (fun p => f (Nat.succ p))
theorem call_eq (u : Nat) (f : Nat → α) : call u f = f u := by cases u <;> rfl

def graphCheck (get edges : Nat → Nat) (i : Nat) : Bool :=
  let t := 113014+i
  call (edges i) fun w =>
  call (get t) fun z =>
    let L := Nat.land (Nat.shiftRight w 2) 262143
    let R := Nat.shiftRight w 20
    let j := Nat.land w 3
    call (get L) fun a =>
    call (get R) fun b =>
      decide (L < t ∧ R < t ∧ first (decode z) j = decode a ∧ second (decode z) j = decode b)

def Cells (f : Nat → Nat → Nat → Nat → Prop) (get : Nat → Nat) (i : Nat) :=
  Safe f (decode (get i))

theorem joined {f : Nat → Nat → Nat → Nat → Prop} {get edges : Nat → Nat}
    (h : ∀ i < 113002, graphCheck get edges i = true)
    (hl : ∀ i < 113014, Cells f get i) (i : Nat) (hi : i < 226016) :
    Cells f get i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases he : i < 113014
    · exact hl i he
    have H := h (i-113014) (by omega)
    simp only [graphCheck,call_eq,decide_eq_true_eq,Nat.add_sub_of_le (Nat.le_of_not_gt he)] at H
    obtain ⟨ha,hb,hL,hR⟩ := H
    intro u k n m ho hu
    rcases partition hu ho (Nat.land (edges (i-113014)) 3) with e|e
    · rw [hL] at e
      exact ih _ ha (by omega) u k n m ho e
    · rw [hR] at e
      exact ih _ hb (by omega) u k n m ho e

def rangeCheck (f : Nat → Bool) (a b : Nat) := (List.range' a b).all f
theorem range_ok {f : Nat → Bool} {a b : Nat} (h : rangeCheck f a b = true)
    (i : Nat) (ha : a ≤ i) (hb : i < a+b) : f i = true :=
  List.all_eq_true.mp h i (by simp [ha,hb])

theorem more {f : Nat → Bool} {i j k : Nat} (h : rangeCheck f 0 i = true)
    (e : rangeCheck f i j = true) (d : i+j=k) :
    rangeCheck f 0 k = true := by
  subst k
  unfold rangeCheck at *
  rw [← List.range'_append_1,Nat.zero_add,List.all_append,h,e]
  rfl
#print axioms joined
end Forest
