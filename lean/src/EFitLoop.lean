import ESeriesMoment
import ESeriesHeat
import EFitIntExp

/-! A single local recurrence check serves both Gaussian moment
calculations. A model can be an integer grid, packed lanes or any
other scalar representation. Only local steps involve the model.
The actual recurrence is always the real Taylor recurrence P. -/
noncomputable section
namespace AppendixE.Fit.Loop
open Real Set Series Series.Thermal
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {α : Type*}
abbrev Relation (α : Type*) := α → ℝ → Prop

def Bounded (C : Relation α) (c : α) (r : ℝ) :=
  ∀ t, C c t → |t| ≤ r
def Widen (C : Relation α) (c d : α) (r : ℝ) :=
  ∀ t, C c t → ∀ s, |s-t| ≤ r → C d s
def Unary (C : Relation α) (a b : α) (f : ℝ → ℝ) :=
  ∀ x, C a x → C b (f x)
def Binary (C : Relation α) (a b c : α) (f : ℝ → ℝ → ℝ) :=
  ∀ x, C a x → ∀ y, C b y → C c (f x y)
def Step (C : Relation α) (a b t p u : α) (i : ℕ) :=
  ∀ x, C a x → ∀ y, C b y → ∀ z, C t z → ∀ w, C p w →
    C u ((x*z+y*w)/(i:ℝ))

structure Trace (C : Relation α) (a b : α) (p : ℕ → α) (n : ℕ) : Prop where
  init : C (p 0) 1
  first : ∀ x, C a x → C (p 1) x
  step : ∀ i, i+2 ≤ n → Step C a b (p (i+1)) (p i) (p (i+2)) (i+2)

structure Fold (C : Relation α) (p s : ℕ → α) (n : ℕ) (f : ℕ → ℝ → ℝ) : Prop where
  init : C (s 0) 0
  step : ∀ i, i ≤ n → Binary C (s i) (p i) (s (i+1)) fun t u => t+f i u

variable {C : Relation α} {a b : α} {x y : ℝ} {p s : ℕ → α} {n k : ℕ}

theorem Trace.eval (tr : Trace C a b p n) (hx : C a x) (hy : C b y) (i : ℕ) (hi : i ≤ n) :
    C (p i) (P x y i) := by
  induction i using Nat.twoStepInduction with
  | zero => rw [P];exact tr.init
  | one => rw [P];exact tr.first _ hx
  | more i ih₀ ih₁ =>
    rw [P]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      tr.step i hi x hx y hy _ (ih₁ (by omega)) _ (ih₀ (by omega))

theorem Fold.eval {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ} (h : Fold C p s n f)
    (hp : ∀ i, i ≤ n → C (p i) (c i)) :
    C (s (n+1)) (∑ i ∈ Finset.range (n+1), f i (c i)) := by
  have hh (j : ℕ) (hj : j ≤ n+1) : C (s j) (∑ i ∈ Finset.range j, f i (c i)) := by
    induction j with
    | zero => simpa using h.init
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact h.step j (by omega) _ (ih (by omega)) _ (hp j (by omega))
  exact hh _ le_rfl

theorem Trace.sum (tr : Trace C a b p n) (hx : C a x) (hy : C b y)
    {f : ℕ → ℝ → ℝ} (hf : Fold C p s n f) :
    C (s (n+1)) (∑ i ∈ Finset.range (n+1), f i (P x y i)) :=
  hf.eval (tr.eval hx hy)

theorem recurrence (x y : ℝ) (n : ℕ) : Rec x y (P x y) n := by
  refine ⟨P.eq_1 _ _,?_⟩
  intro j _
  cases j with
  | zero => simp [prev,P]
  | succ j =>
    rw [P,prev,Nat.cast_succ]
    rw [show (j:ℝ)+1+1=j+2 by ring,mul_div_cancel₀ _ (by positivity)]

theorem Step.of_products {t p u z v : α} {i : ℕ}
    (h₁ : Binary C a t z (· * ·)) (h₂ : Binary C b p v (· * ·))
    (h₃ : Binary C z v u fun x y => (x+y)/(i:ℝ)) : Step C a b t p u i :=
  fun _ hx _ hy _ ht _ hp => h₃ _ (h₁ _ hx _ ht) _ (h₂ _ hy _ hp)

theorem Fold.of_products {q r : ℕ → α} {c : ℕ → ℝ}
    (h₀ : C (s 0) 0) (hc : ∀ i, i ≤ n → C (q i) (c i))
    (hm : ∀ i, i ≤ n → Binary C (p i) (q i) (r i) (· * ·))
    (ha : ∀ i, i ≤ n → Binary C (s i) (r i) (s (i+1)) (· + ·)) :
    Fold C p s n fun i x => x*c i :=
  ⟨h₀,fun i hi _ hx _ hy => ha i hi _ hx _ (hm i hi _ hy _ (hc i hi))⟩

#print axioms Trace.eval
#print axioms Trace.sum
#print axioms recurrence
end AppendixE.Fit.Loop
