import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! Finite-horizon formulation of E.3 on a possibly infinite set of means.
A forbidden stop has no offer. This implements an infinite price without
forming the sum of a finite real number and an extended-real infinity. -/
noncomputable section
namespace WitsExt

/-- A bounded symmetric set of means. Only the upper bound is needed in
the argument. The edges may be specified independently at every point. -/
structure SplitData where
  S : Set ℝ
  zero : 0 ∈ S
  refl : ∀ {x}, x ∈ S → -x ∈ S
  top : ℝ
  bound : ∀ {x}, x ∈ S → x ≤ top
  edge : ℝ → ℝ → Prop
  stop : ℝ → Prop
  c : ℝ → ℝ → ℝ
  b : ℝ → ℝ
  step : ℝ
  advance : 0 < step
  moves : ∀ {x y}, edge x y → x ∈ S ∧ y ∈ S ∧ 0 < y ∧ x + step ≤ y
  allowed : ∀ {x}, stop x → x ∈ S ∧ 0 ≤ x
  K : ℝ
  nonneg : 0 ≤ K
  edge_lb : ∀ {x y}, edge x y → -K ≤ c x y
  stop_lb : ∀ {x}, stop x → -K ≤ b x

namespace SplitData
variable (P : SplitData)

/-- The second index records the total cost of a finite path ending at a stop. -/
inductive Run : ℝ → ℝ → Prop
  | last {x} (hs : P.stop x) : Run x (P.b x)
  | next {x y r} (h : P.edge x y) (tail : Run y r) : Run x (P.c x y + r)

/-- Every nonnegative vertex has a finite path to an allowed stop. -/
def Reaches : Prop := ∀ x ∈ P.S, 0 ≤ x → ∃ r, P.Run x r

def value (x : ℝ) : ℝ := sInf {r | P.Run x r}

/-- Immediate cost if we stop or immediate edge cost plus the proposed continuation. -/
def offers (U : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {r | (P.stop x ∧ r = P.b x) ∨ ∃ y, P.edge x y ∧ r = P.c x y + U y}

def Bellman (U : ℝ → ℝ) : Prop :=
  ∀ x ∈ P.S, 0 ≤ x → IsGLB (P.offers U x) (U x)

variable {P} {x y r : ℝ}

/-- A linear minorant controls all path costs with no compactness assumptions. -/
theorem Run.bound (h : P.Run x r) :
    -P.K + P.K / P.step * (x - P.top) ≤ r := by
  induction h with
  | @last x hs =>
    have hx := P.bound (P.allowed hs).1
    have h0 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg P.nonneg P.advance.le)
      (sub_nonpos.mpr hx)
    linarith only [h0,P.stop_lb hs]
  | @next x y r he _ ih =>
    have ad := mul_le_mul_of_nonneg_left (P.moves he).2.2.2 (div_nonneg P.nonneg P.advance.le)
    have eq := div_mul_cancel₀ P.K P.advance.ne'
    linarith only [ih, ad, eq, P.edge_lb he]

theorem value_le (h : P.Run x r) : P.value x ≤ r :=
  csInf_le (s := {t | P.Run x t}) ⟨_, fun _ ht => Run.bound ht⟩ h

theorem le_value (hr : P.Reaches) (hx : x ∈ P.S) (hx0 : 0 ≤ x)
    (h : ∀ t, P.Run x t → r ≤ t) : r ≤ P.value x :=
  le_csInf (s := {t | P.Run x t}) (hr x hx hx0) h

theorem stop_bound (hs : P.stop x) : P.value x ≤ P.b x := value_le (.last hs)

/-- A minimizing successor need not exist. Bound every continuation separately. -/
theorem edge_bound (hr : P.Reaches) (he : P.edge x y) :
    P.value x ≤ P.c x y + P.value y := by
  have h := P.moves he
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_value hr h.2.1 h.2.2.1.le fun t ht =>
    sub_le_iff_le_add.mpr (by rw [add_comm]; exact value_le (.next he ht))

theorem equation (hr : P.Reaches) : P.Bellman P.value := by
  intro x hx hx0
  constructor
  · rintro t (⟨hs,rfl⟩ | ⟨y,he,rfl⟩)
    · exact stop_bound hs
    · exact edge_bound hr he
  · intro b hb
    apply le_value hr hx hx0
    intro t ht
    cases ht with
    | last hs => exact hb (.inl ⟨hs,rfl⟩)
    | next he ht =>
      exact (hb (.inr ⟨_,he,rfl⟩)).trans (add_le_add_right (value_le ht) _)

theorem offers_nonempty (hr : P.Reaches) (U : ℝ → ℝ) (hx : x ∈ P.S) (hx0 : 0 ≤ x) :
    (P.offers U x).Nonempty := by
  obtain ⟨_,h⟩ := hr x hx hx0
  cases h with
  | last hs => exact ⟨_,.inl ⟨hs,rfl⟩⟩
  | next he _ => exact ⟨_,.inr ⟨_,he,rfl⟩⟩

theorem recursion (hr : P.Reaches) (hx : x ∈ P.S) (hx0 : 0 ≤ x) :
    P.value x = sInf (P.offers P.value x) :=
  ((equation hr x hx hx0).csInf_eq (offers_nonempty hr _ hx hx0)).symm

/-- Uniqueness follows by induction on the remaining distance measured in
units of the minimum advance. Branching need not be finite. -/
theorem unique {U V : ℝ → ℝ} (hu : P.Bellman U) (hv : P.Bellman V)
    (hx : x ∈ P.S) (hx0 : 0 ≤ x) : U x = V x := by
  suffices ∀ n : ℕ, ∀ z ∈ P.S, 0 ≤ z → P.top < z + n * P.step → U z = V z by
    obtain ⟨n,hn⟩ := exists_nat_gt ((P.top - x)/P.step)
    exact this n x hx hx0 (by linarith only [(div_lt_iff₀ P.advance).mp hn])
  intro n
  induction n with
  | zero =>
    intro z hz _ h
    simp at h
    exact ((P.bound hz).not_gt h).elim
  | succ n ih =>
    intro z hz hz0 h
    rw [Nat.cast_succ] at h
    have equiv (y : ℝ) (he : P.edge z y) : U y = V y := by
      obtain ⟨_,hy,hp,hs⟩ := P.moves he
      exact ih y hy hp.le (by linarith only [hs,h])
    have eq : P.offers U z = P.offers V z := by
      ext r
      exact or_congr Iff.rfl (exists_congr fun y => and_congr_right fun he => by rw [equiv y he])
    exact (show IsGLB (P.offers V z) (U z) from eq ▸ hu z hz hz0).unique (hv z hz hz0)

#print axioms equation
#print axioms unique
end SplitData
end WitsExt
