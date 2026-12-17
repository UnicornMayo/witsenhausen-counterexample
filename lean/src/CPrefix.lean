import Witsenhausen.Bellman.Finite

/-! Appendix C, after Proposition C.1. The prefix of decomposable offers
grows by a block at each vertex. Cache just the minimum of the source
terms. Neither costs nor labels need be nonnegative. -/

noncomputable section
namespace Bellman.Sweep.Prefix

variable {V : Type*}

/-- A missing value represents the empty prefix. -/
def least (f : V → ℝ) : List V → Option ℝ
  | [] => none
  | u :: us => some (best (f u) f us)

/-- Read only the block of new sources. -/
def extend (f : V → ℝ) (block : List V) : Option ℝ → Option ℝ
  | none => least f block
  | some m => some (best m f block)

/-- Keep all other offers, including the singleton path. -/
def offer (other shift : ℝ) : Option ℝ → ℝ
  | none => other
  | some m => min (m + shift) other

theorem best_append (a : ℝ) (f : V → ℝ) (p q : List V) :
    best a f (p ++ q) = best (best a f p) f q := by
  induction q using List.reverseRecOn with
  | nil => simp [best]
  | append_singleton q v ih =>
    have h (b : ℝ) (l : List V) : best b f (l ++ [v]) = min (f v) (best b f l) := by
      induction l with
      | nil => rfl
      | cons x xs hx => rw [List.cons_append,best,hx,best,min_left_comm]
    rw [← List.append_assoc,h,ih,h]

theorem extend_eq (f : V → ℝ) (p q : List V) :
    extend f q (least f p) = least f (p ++ q) := by
  cases p with
  | nil => rfl
  | cons x xs => simp only [List.cons_append,least,extend,best_append]

theorem least_congr {f g : V → ℝ} {p : List V} (h : ∀ u ∈ p, f u = g u) :
    least f p = least g p := by
  cases p with
  | nil => rfl
  | cons x xs =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    simp only [least,hx]
    congr 1
    exact (best_spec (g x) f xs).unique (by
      have he : f '' {u | u ∈ xs} = g '' {u | u ∈ xs} := Set.image_congr (fun u hu => hs u hu)
      rw [he]
      exact best_spec _ _ _)

theorem best_shift (a d : ℝ) (f : V → ℝ) (p : List V) :
    best (a+d) (fun u => f u+d) p = best a f p + d := by
  induction p with
  | nil => rfl
  | cons x xs ih => rw [best,ih,best,min_add_add_right]

/-- The shift of the cached minimum competes with an arbitrary real offer. -/
theorem offer_eq (a d : ℝ) (f : V → ℝ) (p : List V) :
    offer a d (least f p) = best a (fun u => f u+d) p := by
  have hm (b c : ℝ) (g : V → ℝ) (l : List V) :
      best (min b c) g l = min b (best c g l) := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [best,ih,best,min_left_comm]
  cases p with
  | nil => rfl
  | cons u us =>
    rw [least,offer,← best_shift,best,← hm,min_comm (f u+d),hm,min_comm]

/-- The predecessor list may be reordered. Only membership matters. -/
theorem best_split (a : ℝ) (f : V → ℝ) {pred p rest : List V}
    (h : ∀ u, u ∈ pred ↔ u ∈ p ∨ u ∈ rest) :
    best a f pred = best (best a f rest) f p := by
  rw [← best_append]
  have he : {u | u ∈ pred} = {u | u ∈ rest ++ p} := by
    ext u
    simp only [Set.mem_ofPred_eq,h,List.mem_append,or_comm]
  apply (best_spec a f pred).unique
  rw [he]
  exact best_spec _ _ _

/-- The non-prefix offers need no decomposition. -/
theorem best_offer (a d : ℝ) (f g : V → ℝ) {pred p rest : List V}
    (h : ∀ u, u ∈ pred ↔ u ∈ p ∨ u ∈ rest)
    (hs : ∀ u ∈ p, f u = g u + d) :
    best a f pred = offer (best a f rest) d (least g p) := by
  rw [best_split a f h,offer_eq]
  apply (best_spec _ _ _).unique
  have he : f '' {u | u ∈ p} = (fun u => g u+d) '' {u | u ∈ p} :=
    Set.image_congr fun u hu => hs u hu
  rw [he]
  exact best_spec _ _ _

variable {r : V → V → Prop} (o : Order r) (c : Costs V)
    (right left vertex : V → ℝ) (empty : ℝ)

/-- The literal Bellman update, with the incoming vertex cost included
in the destination shift. The prefix may be empty. -/
theorem update_eq (t : V → ℝ) (v : V) {p rest : List V}
    (h : ∀ u, u ∈ o.pred v ↔ u ∈ p ∨ u ∈ rest)
    (hs : ∀ u ∈ p, c.step u v = right u + left v - empty + vertex v) :
    update o c t v =
      offer (best (c.start v) (fun u => t u + c.step u v) rest)
        (left v - empty + vertex v) (least (fun u => t u + right u) p) := by
  apply best_offer _ _ _ _ h
  intro u hu
  rw [hs u hu]
  ring

variable (block rest : V → List V)

/-- At each visit, the factored prefix comprises the old one and a
(possibly empty) block of new sources. The remainder can be arbitrary.
The full and shortened adjacency lists need not use the same order. -/
def Growing (factor : V → V → Prop) : List V → List V → Prop
  | _, [] => True
  | p, v :: vs =>
    (∀ u, u ∈ o.pred v ↔ u ∈ p ++ block v ∨ u ∈ rest v) ∧
    (∀ u ∈ p ++ block v, factor u v) ∧
    Growing factor (p ++ block v) vs

variable [DecidableEq V]

/-- A forward sweep with one scalar cache. Its inputs omit the old
prefix, which need not be read again at the next vertex. -/
def sweep : List V → (V → ℝ) → Option ℝ → (V → ℝ)
  | [], t, _ => t
  | v :: vs, t, cache =>
    let m := extend (fun u => t u + right u) (block v) cache
    let a := best (c.start v) (fun u => t u + c.step u v) (rest v)
    let x := offer a (left v - empty + vertex v) m
    sweep vs (Function.update t v x) m

/-- Equality to the unmodified Algorithm 1, including the table updates.
The cached source values are invariant under the next table write
because no predecessor is the vertex being written. -/
theorem sweep_eq {factor : V → V → Prop}
    (hf : ∀ u v, factor u v → c.step u v = right u + left v - empty + vertex v)
    {p vs : List V} (hg : Growing o block rest factor p vs) (t : V → ℝ) :
    sweep c right left vertex empty block rest vs t (least (fun u => t u + right u) p) =
      run o c vs t := by
  induction vs generalizing p t with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨h,hs,hg'⟩ := hg
    have hn (u : V) (hu : u ∈ p ++ block v) : u ≠ v := by
      intro e
      subst u
      exact o.noSelf v ((o.exactly v v).mp ((h v).mpr (Or.inl hu)))
    have he := update_eq o c right left vertex empty t v h (fun u hu => hf u v (hs u hu))
    let t' := Function.update t v (update o c t v)
    have hm : least (fun u => t u + right u) (p ++ block v) =
        least (fun u => t' u + right u) (p ++ block v) := by
      apply least_congr
      intro u hu
      simp only [t',Function.update_of_ne (hn u hu)]
    rw [sweep]
    rw [extend_eq,← he,hm]
    exact ih hg' t'

/-- The graph formulation uses exactly Appendix C's edge identity.
With an empty initial prefix the compressed sweep computes the actual
forward path values for all vertices. -/
theorem forward_eq (g : Graph V) (plan : g.Plan)
    (hg : Growing plan.increasing block rest
      (fun u v => g.edge u v = g.right u + g.left v - empty) [] plan.increasing.vertices) :
    sweep g.forwardCosts g.right g.left g.node empty block rest
      plan.increasing.vertices 0 none = g.fwd := by
  have hf (u v : V) (h : g.edge u v = g.right u + g.left v - empty) :
      g.forwardCosts.step u v = g.right u + g.left v - empty + g.node v := by
    exact congrArg (· + g.node v) h
  exact (sweep_eq plan.increasing g.forwardCosts g.right g.left g.node empty
    block rest hf hg 0).trans plan.forward_eq

omit [DecidableEq V] in
/-- With all node costs written outside the minimum as in Algorithm 1.
The empty-prefix case leaves the ordinary singleton and other offers. -/
theorem forward_update (g : Graph V) (ord : Order g.link) (t : V → ℝ) (v : V)
    {p other : List V} (h : ∀ u, u ∈ ord.pred v ↔ u ∈ p ∨ u ∈ other)
    (hs : ∀ u ∈ p, g.edge u v = g.right u + g.left v - empty) :
    update ord g.forwardCosts t v = g.node v +
      offer (best (g.left v) (fun u => t u + g.edge u v) other)
        (g.left v - empty) (least (fun u => t u + g.right u) p) := by
  change best (g.left v + g.node v) (fun u => t u + (g.edge u v + g.node v)) (ord.pred v) = _
  simp only [← add_assoc]
  rw [best_shift (g.left v) (g.node v) (fun u => t u + g.edge u v),add_comm]
  congr 1
  apply best_offer _ _ _ _ h
  intro u hu
  rw [hs u hu]
  ring

end Bellman.Sweep.Prefix
