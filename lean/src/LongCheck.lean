import IntegerGrid

/-!
# Linear certificate for all long transitions

Positions i and j are the left grid index shifted by 480 and the *reflected*
right grid index shifted by 480, respectively. A long transition satisfies
i+j ≤ 760. For each i a single lower bound on the preceding finish values
therefore suffices for every comparison with the admissible j.
-/
namespace LongGrid

def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && scan f n

theorem scan_ok {f : Nat → Bool} {n : Nat} :
    scan f n = true ↔ ∀ j < n, f j = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, Bool.and_eq_true, ih]
    constructor
    · intro h j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
      · exact h.1
      · exact h.2 j hl
    · intro h
      exact ⟨h n (by omega), fun j hj => h j (by omega)⟩

/-- An inexpensive hint for the prefix lower bound. It is checked below
against the current finish and the preceding hint, so its optimality
and its provenance are immaterial. -/
def pick (i : Nat) :=
  if 745 ≤ i then 745 else if i = 729 then 728
  else if 22 ≤ i ∧ i ≤ 29 then 21 else i

def lower (f : Nat → Int) (i : Nat) := f (pick i)

def floorCheck (f : Nat → Int) (i : Nat) :=
  decide (lower f i ≤ f i ∧ lower f i ≤ lower f (i-1) ∧
    Grid.empty ≤ f i + lower f (760-i) ∧
    (i ≤ 630 → Grid.empty+Grid.longNet+Grid.delta ≤ f i + lower f (min 480 (760-i))))

def row (f : Nat → Int) (rhs : Nat → Nat → Int) (i : Nat) :=
  floorCheck f i && scan (fun k => decide (rhs i k ≤ lower f (760-i))) 38

def check (f : Nat → Int) (rhs : Nat → Nat → Int) : Bool := scan (row f rhs) 761

/-- An optional way to evaluate successive chunks in separate declarations. -/
def chunk (f : Nat → Int) (rhs : Nat → Nat → Int) (start count : Nat) : Bool :=
  scan (fun k => row f rhs (start+k)) count

theorem chunk_extend {f : Nat → Int} {rhs : Nat → Nat → Int} {a k : Nat}
    (ha : scan (row f rhs) a = true) (hk : chunk f rhs a k = true) :
    scan (row f rhs) (a+k) = true := by
  apply scan_ok.mpr
  intro j hj
  by_cases h : j < a
  · exact scan_ok.mp ha _ h
  · have h' := scan_ok.mp hk (j-a) (by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ j)] at h'

variable {f : Nat → Int} {rhs : Nat → Nat → Int}

theorem facts (h : check f rhs = true) {i : Nat} (hi : i ≤ 760) :
    (lower f i ≤ f i ∧ lower f i ≤ lower f (i-1) ∧
      Grid.empty ≤ f i + lower f (760-i) ∧
      (i ≤ 630 → Grid.empty+Grid.longNet+Grid.delta ≤ f i + lower f (min 480 (760-i)))) ∧
    ∀ k < 38, rhs i k ≤ lower f (760-i) := by
  have hs : row f rhs i = true := scan_ok.mp h i (by omega)
  simpa only [row, floorCheck, Bool.and_eq_true, scan_ok, decide_eq_true_eq] using hs

theorem lower_le (h : check f rhs = true) {j k : Nat} (hj : j ≤ k) (hk : k ≤ 760) :
    lower f k ≤ f j := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact (facts h hk).1.1
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl|hl
    · exact (facts h hk).1.1
    · exact Int.le_trans (facts h hk).1.2.1 (ih (by omega) (by omega))

theorem long_price (h : check f rhs = true) {i j : Nat} (hl : i+j ≤ 760)
    (hi : i ≤ 630) (hj : j ≤ 480) :
    Grid.longNet+Grid.delta ≤ f i + f j - Grid.empty := by
  have h₁ := (facts h (by omega : i ≤ 760)).1.2.2.2 hi
  have h₂ := lower_le h (by omega : j ≤ min 480 (760-i)) (by omega)
  omega

theorem nonneg (h : check f rhs = true) {i j : Nat} (hl : i+j ≤ 760) :
    0 ≤ f i + f j - Grid.empty := by
  have h₁ := (facts h (by omega : i ≤ 760)).1.2.2.1
  have h₂ := lower_le h (by omega : j ≤ 760-i) (by omega)
  omega

theorem compare_rhs (h : check f rhs = true) {i j : Nat} (hl : i+j ≤ 760)
    {k : Nat} (hk : k < 38) : rhs i k ≤ f j :=
  Int.le_trans ((facts h (by omega : i ≤ 760)).2 _ hk)
    (lower_le h (by omega : j ≤ 760-i) (by omega))

end LongGrid

