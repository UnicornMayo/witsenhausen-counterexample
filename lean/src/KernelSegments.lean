import KernelBox

namespace SourceKernel

def Segment (f : Nat → Prop) (a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a+n → f i

theorem join {f : Nat → Prop} {a n m : Nat} (u : Segment f a n)
    (v : Segment f (a+n) m) : Segment f a (n+m) := by
  intro i hi hi'
  by_cases h : i < a+n
  · exact u i hi h
  · exact v i (by omega) (by omega)

theorem singleton {f : Nat → Prop} {a : Nat} (h : f a) :
    Segment f a 1 := by
  intro i hi hi'
  exact (show i = a by omega).symm ▸ h

theorem run {p : Nat → Bool} {a n : Nat} (h : every p a n = true) :
    Segment (fun i => p i = true) a n := by
  induction n with
  | zero =>
    intro i hi hi'
    omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    exact join (ih h.2) (singleton h.1)

def Priced (get : Nat → Nat → Nat) (r : Nat) :=
  Segment (fun i => price get r i = true) 0 (if r = 0 then 1601 else 481)

def Verified (get : Nat → Nat → Nat) := Segment (Priced get) 0 39

end SourceKernel
