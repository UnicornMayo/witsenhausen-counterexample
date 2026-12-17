import Witsenhausen.Bellman.Graph
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sort

/-! Algorithm 1. The two directions use the same ordered sweep. Each vertex
has a singleton path. Consequently each minimum starts from a real offer,
including when the adjacency list is empty. -/
noncomputable section
namespace Bellman.Sweep
variable {V : Type*}

/-- A supplied order and adjacency lists. Each vertex is visited once and
each of its predecessors occurs once in the corresponding list. -/
structure Order (r : V → V → Prop) where
  vertices : List V
  covers : ∀ v, v ∈ vertices
  unique : vertices.Nodup
  earlier : vertices.Pairwise (fun x y => ¬ r y x)
  noSelf : ∀ x, ¬ r x x
  pred : V → List V
  exactly : ∀ u v, u ∈ pred v ↔ r u v
  once : ∀ v, (pred v).Nodup

/-- Fold over the actual neighbor list. -/
def best (a : ℝ) (f : V → ℝ) : List V → ℝ
  | [] => a
  | u :: us => min (f u) (best a f us)

/-- Every computed minimum is a listed offer. -/
theorem best_spec (a : ℝ) (f : V → ℝ) (us : List V) :
    IsLeast (insert a (f '' {u | u ∈ us})) (best a f us) := by
  induction us with
  | nil => simp [best,IsLeast,lowerBounds]
  | cons u us ih =>
    rw [best]
    have eq : insert a (f '' {v | v ∈ u :: us}) =
        insert (f u) (insert a (f '' {v | v ∈ us})) := by
      ext y
      simp only [Set.mem_insert_iff,Set.mem_image,Set.mem_ofPred_eq,List.mem_cons]
      constructor
      · rintro (rfl | ⟨x, (rfl | hx), rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨x,hx,rfl⟩)
      · rintro (rfl | rfl | ⟨x,hx,rfl⟩)
        · exact Or.inr ⟨u,Or.inl rfl,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x,Or.inr hx,rfl⟩
    rw [eq]
    constructor
    · rcases min_choice (f u) (best a f us) with h|h
      · exact Or.inl h
      · rw [h]; exact Or.inr ih.1
    · rintro _ (rfl|hx)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2 hx)

structure Costs (V : Type*) where
  start : V → ℝ
  step : V → V → ℝ

variable {r : V → V → Prop} (o : Order r) (c : Costs V)

def update (t : V → ℝ) (v : V) : ℝ :=
  best (c.start v) (fun u => t u + c.step u v) (o.pred v)

/-- Process vertices in the supplied order, starting with any table. -/
def run [DecidableEq V] (l : List V) (t : V → ℝ) : V → ℝ :=
  l.foldl (fun p v => Function.update p v (update o c p v)) t

/-- An application supplies the path decomposition, with both directions. -/
def Decomposes (r : V → V → Prop) (c : Costs V) (S : V → Set ℝ) : Prop :=
  ∀ v x, x ∈ S v ↔ x = c.start v ∨ ∃ u, r u v ∧ ∃ y ∈ S u, x = y + c.step u v

variable {c} {S : V → Set ℝ}

theorem update_correct (hs : Decomposes r c S) (v : V) (t : V → ℝ)
    (ht : ∀ u, r u v → IsLeast (S u) (t u)) :
    IsLeast (S v) (update o c t v) := by
  have h := best_spec (c.start v) (fun u => t u + c.step u v) (o.pred v)
  constructor
  · apply (hs v _).mpr
    rcases h.1 with eq | ⟨u,hu,eq⟩
    · exact Or.inl eq
    · have e := (o.exactly u v).mp hu
      exact Or.inr ⟨u,e,t u,(ht u e).1,eq.symm⟩
  · intro x hx
    rcases (hs v x).mp hx with rfl | ⟨u,he,y,hy,rfl⟩
    · exact h.2 (Or.inl rfl)
    · exact (h.2 (Or.inr ⟨u,(o.exactly u v).mpr he,rfl⟩)).trans
        (add_le_add_left ((ht u he).2 hy) _)

variable [DecidableEq V]

theorem run_correct (hs : Decomposes r c S) (l : List V)
    (ha : l.Pairwise (fun x y => ¬ r y x)) (t : V → ℝ)
    (ht : ∀ v, v ∉ l → IsLeast (S v) (t v)) :
    ∀ v, IsLeast (S v) (run o c l t v) := by
  induction l generalizing t with
  | nil => exact fun v => ht v (by simp)
  | cons x xs ih =>
    obtain ⟨he,hl⟩ := List.pairwise_cons.mp ha
    apply ih hl (Function.update t x (update o c t x))
    intro v hv
    by_cases h : v = x
    · subst v
      rw [Function.update_self]
      apply update_correct o hs
      intro u hu
      apply ht u
      intro hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact o.noSelf _ hu
      · exact he u hm hu
    · rw [Function.update_of_ne h]
      exact ht v (by simp [h,hv])

theorem correct (hs : Decomposes r c S) (t : V → ℝ) :
    ∀ v, IsLeast (S v) (run o c o.vertices t v) :=
  run_correct o hs _ o.earlier t fun v h => False.elim (h (o.covers v))

theorem visits (u v : V) [DecidableRel r] :
    o.vertices.count v = 1 ∧ (o.pred v).count u = if r u v then 1 else 0 := by
  simp [o.unique.count, (o.once v).count, o.covers, o.exactly]

end Bellman.Sweep
