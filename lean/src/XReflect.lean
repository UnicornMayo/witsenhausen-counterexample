import XSplit

/-! E.3, before centering. For a pair of means the two terms in a single
offer are the remainders of the two endpoint costs in (side-cost), after
removing v(x) and v(-y). A set of triples permits arbitrary dependence
on shared switches. The target may depend on those same switches and
already accounts for any allowed errors. -/
noncomputable section
namespace WitsExt.SplitData
open scoped Classical

structure PairOffer where
  right : ℝ
  left : ℝ
  target : ℝ

structure StopOffer where
  remainder : ℝ
  target : ℝ

structure RawData where
  H : ℝ → ℝ
  pair : ℝ → ℝ → Set PairOffer
  terminal : ℝ → Set StopOffer

/-- Residual costs with the equal split, before taking either infimum. -/
def RawData.pairPrices (D : RawData) (x y : ℝ) : Set ℝ :=
  {r | ∃ o ∈ D.pair x y, r = (D.H x / 2 + o.right) + (D.H (-y) / 2 + o.left) - o.target}

def RawData.stopPrices (D : RawData) (x : ℝ) : Set ℝ :=
  {r | ∃ o ∈ D.terminal x, r = D.H x / 2 + o.remainder - o.target}

/-- The infima only concern permitted edges and stops. Neither needs to be attained. -/
structure Centered (P : WitsExt.SplitData) (D : RawData) : Prop where
  even : ∀ x ∈ P.S, D.H (-x) = D.H x
  pair : ∀ {x y}, P.edge x y → IsGLB (D.pairPrices x y) (P.c x y)
  terminal : ∀ {x}, P.stop x → IsGLB (D.stopPrices x) (P.b x)

/-- Exact split of the even cost on the domain, with both original endpoint
contributions tested at every admissible choice of parameters. -/
structure Reflected (P : WitsExt.SplitData) (D : RawData) (v : ℝ → ℝ) : Prop where
  balance : ∀ x ∈ P.S, v x + v (-x) = D.H x
  step_ineq : ∀ {x y}, P.edge x y → ∀ o ∈ D.pair x y,
    o.target ≤ (v x + o.right) + (v (-y) + o.left)
  terminal : ∀ {x}, P.stop x → ∀ o ∈ D.terminal x, o.target ≤ v x + o.remainder

/-- Extending by zero avoids imposing a balance condition outside the means in P.S. -/
def center (P : WitsExt.SplitData) (D : RawData) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ P.S then v x - D.H x / 2 else 0

def RawData.restore (D : RawData) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  D.H x / 2 + ψ x

variable {P : WitsExt.SplitData} {D : RawData} {v ψ : ℝ → ℝ} {x : ℝ}

theorem center_eq (hx : x ∈ P.S) : P.center D v x = v x - D.H x / 2 := by
  simp [center, hx]

theorem Reflected.centered (hv : P.Reflected D v) (h : P.Centered D) :
    P.Split (P.center D v) := by
  constructor
  · intro x
    by_cases hx : x ∈ P.S
    · rw [center_eq (P.refl hx), center_eq hx, h.even x hx]
      linarith only [hv.balance x hx]
    · have hy : -x ∉ P.S := fun ht => hx (by simpa using P.refl ht)
      simp [center, hx, hy]
  · intro x y he
    obtain ⟨hx,hy,_⟩ := P.moves he
    rw [center_eq hy, center_eq hx]
    apply (h.pair he).2
    rintro t ⟨o,ho,rfl⟩
    linarith only [hv.balance y hy, h.even y hy, hv.step_ineq he o ho]
  · intro x hs
    rw [center_eq (P.allowed hs).1]
    apply (h.terminal hs).2
    rintro t ⟨o,ho,rfl⟩
    linarith only [hv.terminal hs o ho]

theorem Split.reflected (hψ : P.Split ψ) (h : P.Centered D)
    (hv : ∀ x ∈ P.S, v x = D.H x / 2 + ψ x) : P.Reflected D v := by
  constructor
  · intro x hx
    rw [hv x hx, hv (-x) (P.refl hx), h.even x hx, hψ.odd x]
    linarith
  · intro x y he o ho
    obtain ⟨hx,hy,_⟩ := P.moves he
    have bound : P.c x y ≤ (D.H x / 2 + o.right) + (D.H (-y) / 2 + o.left) - o.target :=
      (h.pair he).1 ⟨o,ho,rfl⟩
    rw [hv x hx, hv (-y) (P.refl hy), hψ.odd y]
    linarith only [bound,hψ.step_ineq he]
  · intro x hs o ho
    have bound : P.b x ≤ D.H x / 2 + o.remainder - o.target :=
      (h.terminal hs).1 ⟨o,ho,rfl⟩
    rw [hv x (P.allowed hs).1]
    linarith only [bound,hψ.terminal hs]

/-- Exact equivalence for each proposed split, independently of reachability. -/
theorem reflected_iff (h : P.Centered D) : P.Reflected D v ↔ P.Split (P.center D v) := by
  refine ⟨fun hv => hv.centered h, fun hψ => hψ.reflected h ?_⟩
  intro x hx
  rw [center_eq hx]
  linarith

theorem Tests.restore (ht : P.Tests) (h : P.Centered D) (hr : P.Reaches) :
    P.Reflected D (D.restore P.canonical) :=
  (ht.split hr).reflected h fun _ _ => rfl

/-- Proposition E.3 stated directly for the uncentered costs. -/
theorem reflected_split (h : P.Centered D) (hr : P.Reaches) :
    (∃ v, P.Reflected D v) ↔ P.Tests :=
  ⟨fun ⟨_,hv⟩ => (hv.centered h).tests hr, fun ht => ⟨_,ht.restore h hr⟩⟩

theorem Reflected.zero (hv : P.Reflected D v) : v 0 = D.H 0 / 2 := by
  have hz := hv.balance 0 P.zero
  rw [neg_zero] at hz
  linarith only [hz]

theorem Reflected.least (hv : P.Reflected D v) (h : P.Centered D) (hr : P.Reaches)
    (hx : x ∈ P.S) (hx0 : 0 ≤ x) : D.restore P.canonical x ≤ v x := by
  have hl := canonical_le hr (hv.centered h) hx hx0
  rw [center_eq hx] at hl
  unfold RawData.restore
  linarith only [hl]

#print axioms reflected_iff
#print axioms Tests.restore
#print axioms reflected_split
#print axioms Reflected.zero
#print axioms Reflected.least
end WitsExt.SplitData
