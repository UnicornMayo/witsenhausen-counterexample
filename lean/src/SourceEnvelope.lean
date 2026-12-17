import TiltTerms
import Mathlib.Analysis.Convex.Continuous

/-!
# The global source comparison is an attained semiconcave envelope

Every primitive price has a global upper support with the same quadratic
coefficient 1/25. Their pointwise infimum inherits that coefficient.
The infimum is attained since the site parameter intervals are compact.
-/
noncomputable section
namespace AppendixC.Source.Book
open Set

variable {I : Type*} [Fintype I] (B : Book I) (a b : I) (R : I → ℝ)

def trueValues (x : ℝ) : Set ℝ :=
  {r | ∃ f, B.TrueTerm a b R f ∧ f x = r}

def envelope (x : ℝ) := sInf (B.trueValues a b R x)

lemma trueValues_compact (x : ℝ) : IsCompact (B.trueValues a b R x) := by
  let E := {e : I × I // e ∈ B.edges ∧
    R e.1 + R e.2 + 5/9 < (B.A e.2).site - (B.A e.1).site}
  let D := fun e : E =>
    distanceTerm ((B.A e.val.1).site + R e.val.1) ((B.A e.val.2).site - R e.val.2) x
  let C := fun i : I => siteCap (B.A i).site x
  let L := fun (i : I) (t : ℝ) => localTerm (B.A i).mask (B.A i).site (B.trueMark i) t x
  have he : B.trueValues a b R x =
      insert 0.48 (insert (leftWing ((B.A a).site - R a) x)
        (insert (rightWing ((B.A b).site + R b) x)
          (range C ∪ range D ∪ (⋃ i : I, L i '' Icc 0 (extent (B.A i).mask))))) := by
    ext w
    simp only [trueValues, mem_ofPred_eq, mem_insert_iff, mem_union, mem_range, mem_iUnion,
      mem_image, mem_Icc]
    constructor
    · rintro ⟨f, hf, rfl⟩
      cases hf with
      | cap => exact Or.inl rfl
      | left => exact Or.inr (Or.inl rfl)
      | right => exact Or.inr (Or.inr (Or.inl rfl))
      | site i => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨i,rfl⟩))))
      | marked i t ht ht' => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,t,⟨ht,ht'⟩,rfl⟩)))
      | gap e h h' => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨⟨e,h,h'⟩,rfl⟩))))
    · rintro (rfl|rfl|rfl|((⟨i,rfl⟩|⟨e,rfl⟩)|⟨i,t,⟨ht,ht'⟩,rfl⟩))
      · exact ⟨_, .cap, rfl⟩
      · exact ⟨_, .left, rfl⟩
      · exact ⟨_, .right, rfl⟩
      · exact ⟨_, .site i, rfl⟩
      · exact ⟨_, .gap e.val e.property.1 e.property.2, rfl⟩
      · exact ⟨_, .marked i t ht ht', rfl⟩
  rw [he]
  apply IsCompact.insert
  apply IsCompact.insert
  apply IsCompact.insert
  apply IsCompact.union ((finite_range C).isCompact.union (finite_range D).isCompact)
  apply isCompact_iUnion
  intro i
  apply isCompact_Icc.image
  unfold L localTerm
  cases h : (B.A i).mask <;> simp only [Bool.false_eq_true, ↓reduceIte, WA, WC] <;> fun_prop

theorem envelope_attained (x : ℝ) :
    ∃ f, B.TrueTerm a b R f ∧ f x = B.envelope a b R x :=
  (B.trueValues_compact a b R x).sInf_mem ⟨0.48, _, .cap, rfl⟩

theorem envelope_le {f : ℝ → ℝ} (hf : B.TrueTerm a b R f) (x : ℝ) :
    B.envelope a b R x ≤ f x :=
  csInf_le (B.trueValues_compact a b R x).bddBelow ⟨f, hf, rfl⟩


private lemma local_tangent (A : Bool) (z m x t : ℝ) (ht : 0 ≤ t) :
    ∃ l : ℝ, ∀ y : ℝ, localTerm A z m t y - y^2/25 ≤
      localTerm A z m t x - x^2/25 + l*(y-x) := by
  let v := if A then tilt z else 0
  change ∃ l : ℝ, ∀ y : ℝ,
    (y-z)^2/25 + (if A then WA t m else WC t m) - (2/25)*t*|y-z+v| - y^2/25 ≤
    (x-z)^2/25 + (if A then WA t m else WC t m) - (2/25)*t*|x-z+v| - x^2/25 + l*(y-x)
  by_cases h : 0 ≤ x-z+v
  · refine ⟨-2*(z+t)/25, fun y => ?_⟩
    rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (y-z+v)) ht]
  · refine ⟨-2*(z-t)/25, fun y => ?_⟩
    rw [abs_of_neg (lt_of_not_ge h)]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (y-z+v)) ht]

variable {B a b R}

theorem TrueTerm.tangent {f : ℝ → ℝ} (hf : B.TrueTerm a b R f) (x : ℝ) :
    ∃ l : ℝ, ∀ y : ℝ, f y - y^2/25 ≤ f x - x^2/25 + l*(y-x) := by
  cases hf with
  | cap =>
    refine ⟨-2*x/25, fun y => ?_⟩
    linarith only [sq_nonneg (x-y)]
  | site i =>
    refine ⟨-2*(B.A i).site/25, fun y => ?_⟩
    unfold siteCap
    exact le_of_eq (by ring)
  | marked i t ht _ => exact local_tangent _ _ _ x t ht
  | left =>
    let L := (B.A a).site - R a
    refine ⟨2*(max (x-L) 0-x)/25, fun y => ?_⟩
    have h := positive_square (x-L) (y-x)
    rw [show x-L+(y-x) = y-L by ring] at h
    change leftWing L y - y^2/25 ≤ leftWing L x - x^2/25 + _
    unfold leftWing
    linarith only [h]
  | right =>
    let U := (B.A b).site + R b
    refine ⟨-2*(max (U-x) 0+x)/25, fun y => ?_⟩
    have h := positive_square (U-x) (x-y)
    rw [show U-x+(x-y) = U-y by ring] at h
    change rightWing U y - y^2/25 ≤ rightWing U x - x^2/25 + _
    unfold rightWing
    linarith only [h]
  | gap e _ hl =>
    let L := (B.A e.1).site + R e.1
    let U := (B.A e.2).site - R e.2
    refine ⟨2*(max (x-U) 0 - max (L-x) 0 - x)/25, fun y => ?_⟩
    have h := interval_square (L-x) (x-U) (y-x) (by unfold L U; linarith only [hl])
    rw [show L-x-(y-x) = L-y by ring, show x-U+(y-x) = y-U by ring] at h
    change distanceTerm L U y - y^2/25 ≤ distanceTerm L U x - x^2/25 + _
    unfold distanceTerm
    linarith only [h]

variable (B a b R)

theorem envelope_concave :
    ConcaveOn ℝ univ (fun x => B.envelope a b R x - x^2/25) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  let z := u*x+v*y
  obtain ⟨f, hf, heq⟩ := B.envelope_attained a b R z
  obtain ⟨l, hl⟩ := hf.tangent z
  have h (w : ℝ) : B.envelope a b R w - w^2/25 ≤
      B.envelope a b R z - z^2/25 + l*(w-z) := by
    rw [← heq]
    exact (sub_le_sub (B.envelope_le a b R hf w) le_rfl).trans (hl w)
  refine (add_le_add (mul_le_mul_of_nonneg_left (h x) hu) (mul_le_mul_of_nonneg_left (h y) hv)).trans ?_
  have ha : u*(x-z)+v*(y-z) = 0 := by
    rw [mul_sub, mul_sub]
    change u*x-u*z+(v*y-v*z)=0
    linarith only [congrArg (fun t => t*z) huv, show u*x+v*y=z by rfl]
  change _ ≤ B.envelope a b R z - z^2/25
  linarith only [congrArg (fun t => t*(B.envelope a b R z-z^2/25)) huv,
    congrArg (fun t => l*t) ha]

theorem envelope_continuous : Continuous (B.envelope a b R) := by
  have h := continuousOn_univ.mp ((B.envelope_concave a b R).continuousOn isOpen_univ)
  have hc := h.add (show Continuous (fun x : ℝ => x^2/25) by fun_prop)
  simpa only [Pi.add_def, sub_add_cancel] using hc

end AppendixC.Source.Book
