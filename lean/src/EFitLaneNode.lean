import EFitLaneInput
import EBitSqrt
import ELaneMoment

/-! Concrete implementation of the scalar arithmetic instructions.
A natural-number tag is exact and enables direct integer division,
including by a factorial or a literal power of two. The candidate
grids and center indices are unrestricted proof hints. -/
noncomputable section
namespace AppendixE.Lane
open Sign Fit.Code Fit.Loop
set_option maxHeartbeats 3500000
set_option maxRecDepth 9800

structure Node where
  ball : Model
  tag : Option ℕ := none

def Format.Accept (F : Format) (x y : ℝ) (a : Node) (s : ℝ) :=
  F.Valid x y a.ball s ∧ ∀ n, a.tag=some n → s=n

def Format.start (F : Format) (c : Leaf) : Node :=
  ⟨F.input c,match c with | .nat n => some n | _ => none⟩

def node (a : Model) : Node := ⟨a,none⟩

structure Guides where
  root : Model → Grid
  inv : Model → Grid
  log : Model → Grid
  exp : Model → ℕ × ℕ
  mom : Model → Model → Model → ℕ × ℕ

def Format.exponential (F : Format) (g : Guides) (a : Model) :=
  let h := g.exp a
  F.expTaylor a h.1 h.2
def Format.logarithm (F : Format) (g : Guides) (a : Model) :=
  let q := g.log a
  F.log a (F.exponential g ((F.hint q).map Ball.neg)) q
def Format.ratioNode (F : Format) (g : Guides) (a b : Node) :=
  match b.tag with
  | some n => node (F.divide a.ball n)
  | none => node (F.prod a.ball (F.inv b.ball (g.inv b.ball)))
def Format.powerNode (F : Format) (a : Node) (n : ℕ) : Node :=
  ⟨F.power a.ball n,a.tag.map (· ^ n)⟩

/-- Reference substitution and heat aggregation are independent
passes. Their successful results are the two non-arithmetic inputs. -/
structure Special where
  lift : Field → Model → Model
  heat : ℕ → Model → Model → Model

structure Special.Safe (s : Special) (F : Format) (x y : ℝ) : Prop where
  lift : ∀ i a, Unary (F.Valid x y) a (s.lift i a) i.get
  heat : ∀ i a b, Binary (F.Valid x y) a b (s.heat i a b) fun d L => Series.heat d L i

def Format.unary (F : Format) (g : Guides) (s : Special) (f : Single) (a : Node) :=
  match f with
  | .neg => node (a.ball.map Ball.neg)
  | .root => node (F.sqrt a.ball (g.root a.ball))
  | .exp => node (F.exponential g a.ball)
  | .log => node (F.logarithm g a.ball)
  | .pow n => F.powerNode a n
  | .lift i => node (s.lift i a.ball)

def Format.binary (F : Format) (g : Guides) (s : Special) (f : PairOp) (a b : Node) :=
  match f with
  | .add => node (F.plus a.ball b.ball)
  | .sub => node (F.sub a.ball b.ball)
  | .mul => node (F.prod a.ball b.ball)
  | .div => F.ratioNode g a b
  | .heat i => node (s.heat i a.ball b.ball)

variable {F : Format} {x y u v : ℝ} {a b : Node} {s : Special}
theorem Format.Valid.packNode {p : Model} (h : F.Valid x y p u) :
    F.Accept x y (node p) u := ⟨h,by simp [node]⟩

theorem Format.Accept.start (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) (c : Leaf) :
    F.Accept x y (F.start c) (c.val x y) := by
  refine ⟨Format.Valid.input hx hy c,?_⟩
  cases c <;> simp [Format.start,Leaf.val]

theorem Format.Accept.powerNode (ha : F.Accept x y a u) (n : ℕ) :
    F.Accept x y (F.powerNode a n) (u^n) := by
  refine ⟨ha.1.power _,?_⟩
  intro k hk
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hk
  rw [ha.2 j hj,Nat.cast_pow]

theorem Format.Accept.ratioNode (ha : F.Accept x y a u) (hb : F.Accept x y b v)
    (g : Guides) : F.Accept x y (F.ratioNode g a b) (u/v) := by
  unfold Format.ratioNode
  split
  next i h => rw [hb.2 i h]; exact (ha.1.divide i).packNode
  rw [div_eq_mul_inv]
  exact (ha.1.prod (hb.1.inv _)).packNode

theorem Format.Valid.exponential {a : Model} (ha : F.Valid x y a u) (g : Guides) :
    F.Valid x y (F.exponential g a) (Real.exp u) := ha.expTaylor _ _

theorem Format.Valid.logarithm {a : Model} (ha : F.Valid x y a u) (g : Guides) :
    F.Valid x y (F.logarithm g a) (Real.log u) :=
  ha.log ((Format.Valid.hint _).neg.exponential g)

theorem Format.unary_valid (g : Guides) (h : s.Safe F x y) (f : Single) (a : Node) :
    Unary (F.Accept x y) a (F.unary g s f a) f.val := by
  intro t ht
  cases f with
  | neg => exact ht.1.neg.packNode
  | root => exact (ht.1.sqrt _).packNode
  | exp => exact (ht.1.exponential _).packNode
  | log => exact (ht.1.logarithm _).packNode
  | pow n => exact ht.powerNode n
  | lift i => exact (h.lift i _ _ ht.1).packNode

theorem Format.binary_valid (g : Guides) (h : s.Safe F x y) (f : PairOp) (a b : Node) :
    Binary (F.Accept x y) a b (F.binary g s f a b) f.val := by
  intro t ht v hv
  cases f with
  | add => exact (ht.1.plus hv.1).packNode
  | sub => exact (ht.1.sub hv.1).packNode
  | mul => exact (ht.1.prod hv.1).packNode
  | div => exact ht.ratioNode hv g
  | heat i => exact (h.heat i _ _ _ ht.1 _ hv.1).packNode

#print axioms Format.unary_valid
#print axioms Format.binary_valid
end AppendixE.Lane
