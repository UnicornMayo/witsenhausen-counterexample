import Std

/-!
A Bellman certificate for the path comparison. All prices are signed integers
after clearing a common denominator. No enumeration of the manuscript's
vertices or Gaussian estimates is required by this abstract result.
-/

namespace OrderedPath

universe u

structure Model (V : Type u) where
  rank : V → Nat
  edge : V → V → Prop
  forward : ∀ {i j}, edge i j → rank i < rank j
  node : V → Int
  left : V → Int
  right : V → Int
  gap : V → V → Int
  empty : Int

variable {V : Type u} {g : Model V}

/-- The last vertex and the cost up to and including that vertex. -/
inductive Prefix (g : Model V) : V → Int → Prop where
  | first (i : V) : Prefix g i (g.left i + g.node i)
  | step {i j a} : Prefix g i a → g.edge i j →
      Prefix g j (a + g.gap i j + g.node j)

/-- The first vertex and the cost from that vertex through the right end. -/
inductive Suffix (g : Model V) : V → Int → Prop where
  | last (j : V) : Suffix g j (g.node j + g.right j)
  | step {i j b} : g.edge i j → Suffix g j b →
      Suffix g i (g.node i + g.gap i j + b)

/-- These inequalities and a tight choice at each vertex express the minimum
    in the Bellman recursion. They also cover the case of no predecessor. -/
structure Bellman (g : Model V) (D : V → Int) : Prop where
  start : ∀ i, D i ≤ g.left i + g.node i
  extend : ∀ {i j}, g.edge i j → D j ≤ D i + g.gap i j + g.node j
  tight : ∀ j, D j = g.left j + g.node j ∨
      ∃ i, g.edge i j ∧ D j = D i + g.gap i j + g.node j

variable {D : V → Int}

/-- The certificate gives a lower bound even if no attaining choice is used. -/
theorem prefix_lower (b : Bellman g D) {i : V} {a : Int}
    (p : Prefix g i a) : D i ≤ a := by
  induction p with
  | first i => exact b.start i
  | step _ e ih => have := b.extend e; omega

/-- Strict ordering is used only to terminate the chain of tight predecessors. -/
theorem attained (b : Bellman g D) (j : V) : Prefix g j (D j) := by
  suffices h : ∀ n i, g.rank i < n → Prefix g i (D i) from
    h (g.rank j + 1) j (by omega)
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rcases b.tight i with e | ⟨k, hk, e⟩
    · rw [e]
      exact .first i
    · have := g.forward hk
      rw [e]
      exact .step (ih k (by omega)) hk

theorem unique {D' : V → Int} (b : Bellman g D) (c : Bellman g D') : D = D' := by
  funext i
  have hl := prefix_lower b (attained c i)
  have hr := prefix_lower c (attained b i)
  omega

structure Reflection (g : Model V) (r : V → V) : Prop where
  inv : ∀ i, r (r i) = i
  arcs : ∀ {i j}, g.edge i j → g.edge (r j) (r i)
  price : ∀ i j, g.gap (r j) (r i) = g.gap i j
  cost : ∀ i, g.node (r i) = g.node i
  ends : ∀ i, g.left (r i) = g.right i

variable {r : V → V}

theorem reflect_path (s : Reflection g r) {i : V} {a : Int} :
    Suffix g i a ↔ Prefix g (r i) a := by
  constructor
  · intro h
    induction h with
    | last i =>
      have e := Prefix.first (g:=g) (r i)
      rw [s.ends, s.cost, Int.add_comm] at e
      exact e
    | @step i j b e _ ih =>
      have f := Prefix.step ih (s.arcs e)
      rw [s.price, s.cost] at f
      rwa [show g.node i + g.gap i j + b = b + g.gap i j + g.node i by omega]
  · have rev : ∀ {j x}, Prefix g j x → Suffix g (r j) x := by
      intro j x h
      induction h with
      | first j =>
        have e := Suffix.last (g:=g) (r j)
        rw [← s.ends, s.inv, s.cost, Int.add_comm] at e
        exact e
      | @step i j a _ e ih =>
        have f := Suffix.step (s.arcs e) ih
        rw [s.price, s.cost] at f
        rwa [show a + g.gap i j + g.node j = g.node j + g.gap i j + a by omega]
    intro p
    have f := rev p
    rwa [s.inv] at f

/-- A witness in a complete path. Completely unrestricted predicates on
    witnesses can specify all paths, a failure class or the union of classes. -/
inductive Witness (V : Type u) where
  | empty
  | start (i : V)
  | finish (i : V)
  | crossing (i j : V)

def Allowed (g : Model V) : Witness V → Prop
  | .crossing i j => g.edge i j
  | _ => True

def Through (g : Model V) : Witness V → Int → Prop
  | .empty, c => c = g.empty
  | .start i, c => ∃ a, Suffix g i a ∧ c = g.left i + a
  | .finish i, c => ∃ a, Prefix g i a ∧ c = a + g.right i
  | .crossing i j, c => g.edge i j ∧
      ∃ a b, Prefix g i a ∧ Suffix g j b ∧ c = a + g.gap i j + b

def price (g : Model V) (D : V → Int) (r : V → V) : Witness V → Int
  | .empty => g.empty
  | .start i => g.left i + D (r i)
  | .finish i => D i + g.right i
  | .crossing i j => D i + g.gap i j + D (r j)

theorem witnessed_minimum (b : Bellman g D) (s : Reflection g r)
    (w : Witness V) (hw : Allowed g w) :
    Through g w (price g D r w) ∧ ∀ c, Through g w c → price g D r w ≤ c := by
  have suf (i : V) := (reflect_path (i:=i) s).mpr (attained b (r i))
  have low {i a} (p : Suffix g i a) : D (r i) ≤ a :=
    prefix_lower b ((reflect_path s).mp p)
  cases w with
  | empty => simp [Through, price]
  | start i =>
    refine ⟨⟨_, suf i, rfl⟩, ?_⟩
    rintro c ⟨a,ha,hc⟩
    simp only [price]
    have := low ha
    omega
  | finish i =>
    refine ⟨⟨_, attained b i, rfl⟩, ?_⟩
    rintro c ⟨a,ha,hc⟩
    simp only [price]
    have := prefix_lower b ha
    omega
  | crossing i j =>
    refine ⟨⟨hw, _, _, attained b i, suf j, rfl⟩, ?_⟩
    rintro c ⟨_,a,t,ha,ht,hc⟩
    simp only [price]
    have := low ht
    have := prefix_lower b ha
    omega

/-- An arbitrary union of bad-vertex and bad-edge events needs one pass.
    No extra Boolean state or disjointness condition is necessary. -/
theorem bad_paths (b : Bellman g D) (s : Reflection g r) (bad : Witness V → Prop)
    (floor : Int) :
    (∀ w, Allowed g w → bad w → floor ≤ price g D r w) ↔
    (∀ w c, bad w → Through g w c → floor ≤ c) := by
  constructor
  · intro h w c fail p
    have a : Allowed g w := by
      cases w with
      | crossing i j => exact p.1
      | _ => trivial
    exact Int.le_trans (h w a fail) ((witnessed_minimum b s w a).2 c p)
  · intro h w a fail
    exact h w _ fail (witnessed_minimum b s w a).1

theorem long_gap (s : Reflection g r) (D : V → Int) {i j : V}
    (h : g.gap i j = g.right i + g.left j - g.empty) :
    price g D r (.crossing i j) =
      price g D r (.finish i) + price g D r (.finish (r j)) - g.empty := by
  simp only [price, h, ← s.ends, s.inv]
  omega

end OrderedPath

namespace OrderedPath

universe u
variable {V : Type u} (g : Model V)

/-- One local update, including the option of starting at this vertex. -/
def update [DecidableRel g.edge] (D : V → Int) (j : V) : List V → Int
  | [] => g.left j + g.node j
  | i :: l =>
    if g.edge i j then min (D i + g.gap i j + g.node j) (update D j l)
    else update D j l

theorem update_spec [DecidableRel g.edge] (D : V → Int) (j : V) (l : List V) :
    update g D j l ≤ g.left j + g.node j ∧
    (∀ i ∈ l, g.edge i j → update g D j l ≤ D i + g.gap i j + g.node j) ∧
    (update g D j l = g.left j + g.node j ∨
      ∃ i, g.edge i j ∧ update g D j l = D i + g.gap i j + g.node j) := by
  induction l with
  | nil => simp [update]
  | cons i l ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    simp only [update, List.mem_cons]
    split
    next e =>
      refine ⟨by omega, ?_, ?_⟩
      · intro k hk ek
        rcases hk with rfl|hk
        · omega
        · have := h1 k hk ek
          omega
      · by_cases h : D i + g.gap i j + g.node j ≤ update g D j l
        · right
          exact ⟨i, e, by omega⟩
        · rw [show min (D i + g.gap i j + g.node j) (update g D j l)
                    = update g D j l by omega]
          exact h2
    next e =>
      refine ⟨h0, ?_, h2⟩
      intro k hk ek
      rcases hk with rfl|hk
      · contradiction
      · exact h1 k hk ek

/-- Synchronous evaluation is a simple reference implementation.
    The optimized sweep can be compared to it by certificate uniqueness. -/
def sweep [DecidableRel g.edge] (l : List V) : Nat → V → Int
  | 0 => fun _ => 0
  | n + 1 => fun j => update g (sweep l n) j l

theorem stable [DecidableRel g.edge] (l : List V) (n : Nat) :
    ∀ j, g.rank j < n → sweep g l (n+1) j = sweep g l n j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    change update g (sweep g l (n+1)) j l = update g (sweep g l n) j l
    suffices h : ∀ l', update g (sweep g l (n+1)) j l' =
        update g (sweep g l n) j l' from h l
    intro l'
    induction l' with
    | nil => rfl
    | cons i l' hi =>
      by_cases e : g.edge i j
      · have := g.forward e
        simp only [update, e, hi, ih i (by omega)]
      · simp [update, e, hi]

theorem sweep_correct [DecidableRel g.edge] (l : List V)
    (covers : ∀ i, i ∈ l) (n : Nat) (hn : ∀ i, g.rank i < n) :
    Bellman g (sweep g l n) := by
  have e (j : V) : sweep g l n j = update g (sweep g l n) j l :=
    (stable g l n j (hn j)).symm
  constructor
  · intro j
    rw [e j]
    exact (update_spec g _ j l).1
  · intro i j h
    rw [e j]
    exact (update_spec g _ j l).2.1 i (covers i) h
  · intro j
    rw [e j]
    exact (update_spec g _ j l).2.2

/-- Appending a suffix to the rest of a path always gives a complete
    path. The node at the join may only be charged once. -/
def Complete (a : Int) : Prop :=
  a = g.empty ∨ ∃ j c, Prefix g j c ∧ a = c + g.right j

theorem join {i : V} {x y : Int} (p : Prefix g i x) (q : Suffix g i y) :
    Complete g (x + y - g.node i) := by
  induction q generalizing x with
  | last j => exact .inr ⟨j, _, p, by omega⟩
  | @step i j b e _ ih =>
    have t := ih (Prefix.step p e)
    rwa [show x + (g.node i + g.gap i j + b) - g.node i =
              x + g.gap i j + g.node j + b - g.node j by omega]

theorem through_complete {w : Witness V} {c : Int} (h : Through g w c) :
    Complete g c := by
  cases w with
  | empty => exact .inl h
  | finish j => exact .inr ⟨j,h⟩
  | start i =>
    obtain ⟨a,q,e⟩ := h
    have := join g (.first i) q
    rwa [show c = g.left i + g.node i + a - g.node i by omega]
  | crossing i j =>
    obtain ⟨e,x,y,p,q,hc⟩ := h
    have := join g (.step p e) q
    rwa [show c = x + g.gap i j + g.node j + y - g.node j by omega]

/-- The returned gross minimum is exact when the empty list or an end
    attains the reported lower bound. -/
theorem optimum {D : V → Int} (cert : Bellman g D) (M : Int)
    (h0 : M ≤ g.empty) (h1 : ∀ i, M ≤ D i + g.right i)
    (hit : M = g.empty ∨ ∃ i, M = D i + g.right i) :
    Complete g M ∧ ∀ c, Complete g c → M ≤ c := by
  constructor
  · rcases hit with he | ⟨i,hi⟩
    · exact .inl he
    · exact .inr ⟨i, D i, attained cert i, hi⟩
  · rintro c (h|⟨i,a,p,e⟩)
    · omega
    · have := prefix_lower cert p
      have := h1 i
      omega

end OrderedPath
