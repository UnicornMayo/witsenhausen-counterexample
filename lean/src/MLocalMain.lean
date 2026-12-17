import MLocalIdentity
import MLocalTotal
import MLocalMass
import MScalarRestrict

/-! Proposition 5.2. Index the n+1 groups from 0 to n.
The proof works even if the supplied corrections differ by group. -/
noncomputable section
namespace MainPaper.Local
open MeasureTheory MainPaper.Scalar
set_option maxHeartbeats 1800000

structure Partition (n : ℕ) where
  t : Fin (n+2) → ℝ
  increasing : StrictMono t
  z : Fin (n+1) → ℝ
  L : Fin (n+1) → ℝ → ℝ
  R : Fin (n+1) → ℝ → ℝ

variable {n : ℕ}
namespace Partition

/-- Evaluate the neighboring corrections. The optional action on the left
is reflected. Each function may carry the mass and one-sided choices of its group. -/
def ofCorrections (t : Fin (n+2) → ℝ) (ht : StrictMono t) (z : Fin (n+1) → ℝ)
    (δ : Fin (n+1) → ℝ → Option ℝ → ℝ → ℝ) : Partition n where
  t := t
  increasing := ht
  z := z
  L i := δ i (-z i) (if hi : 0 < i.val then some (-z ⟨i.val-1,by omega⟩) else none)
  R i := δ i (z i) (if hi : i.val+1 < n+1 then some (z ⟨i.val+1,hi⟩) else none)

variable (P : Partition n)
def block (i : Fin (n+1)) : Group :=
  ⟨P.z i,P.t i.castSucc,P.t i.succ,P.L i,P.R i⟩

def lo := P.t 0
def hi := P.t (Fin.last (n+1))
def I := Set.Icc P.lo P.hi

theorem span : P.lo ≤ P.hi := P.increasing.monotone (Fin.zero_le _)

def total (G : Measure ℝ) (c : Scheme) (J₀ η₀ : ℝ) (η : Fin (n+1) → ℝ) :=
  J₀ + (∑ i : Fin n, (right G c (P.block i.castSucc) + left G c (P.block i.succ))) +
    left G c (P.block 0) + right G c (P.block (Fin.last n)) -
    J₀ * (tail G (-P.lo) + tail G P.hi) - (η₀ + ∑ i, η i)

structure Bounds (G : Measure ℝ) (c : Scheme) (J₀ η₀ : ℝ)
    (η : Fin (n+1) → ℝ) (JI : ℝ) : Prop where
  valid : c.Valid
  error : 0 ≤ η₀ ∧ ∀ i, 0 ≤ η i
  finite : ∀ i, FiniteTerms G c (P.block i)
  ref : ∀ i, c.v (-P.z i) + c.v (P.z i) - η i ≤ reference G c (P.z i)
  cost : J₀ * G.real P.I + (∑ i, localCost G c (P.block i)) - η₀ ≤ JI
end Partition

variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G]
    {P : Partition n} {c : Scheme} {J₀ η₀ : ℝ} {η : Fin (n+1) → ℝ}

theorem local_total (hs : G.map (fun x => -x) = G)
    {J JI : ℝ} (hb : P.Bounds G c J₀ η₀ η JI) (hcost : JI ≤ J) :
    P.total G c J₀ η₀ η ≤ J :=
  aggregate (fun i => left G c (P.block i)) (fun i => right G c (P.block i))
    (fun i => localCost G c (P.block i)) η hcost hb.cost (interval_mass hs P.span)
    (fun i => local_lower hs hb.valid (hb.finite i) (hb.ref i))

theorem fitted_local (hs : G.map (fun x => -x) = G) {a : ℝ} {S : ℝ → ℝ}
    (ha : 0 ≤ a) (hS : Measurable S) (hc : Integrable (fun x => (S x-x)^2) G)
    (h₂ : Integrable (fun x => (S x)^2) G)
    (hb : P.Bounds G c J₀ η₀ η (fittedCost a (G.restrict P.I) S)) :
    P.total G c J₀ η₀ η ≤ fittedCost a G S :=
  local_total hs hb (fittedCost_restrict ha hS hc h₂ P.I)
#print axioms local_total
#print axioms fitted_local
end MainPaper.Local
