import EPairTest

/-! The denominator tests need only coarse bounds on the gradient.
No multiplication of the switch by an approximate slope is needed. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real Set Price
set_option maxHeartbeats 2500000
variable {e : Edge} {a g : Cuts}

theorem coarse (he : Admissible e) (ha : e.Box a)
    (h₀ : |g 0| ≤ 0.06) (h₁ : |g 1| ≤ 0.13) : Denoms a g := by
  have hz := he.within.mean
  have hl : e.z-4.4 ≤ a 0 := (ha 0).1
  have hr : a 0 ≤ e.z-1.90 := (ha 0).2
  have hj : a 1 ≤ 21.81 := le_trans (show a 1 ≤ min 21.81 _ from (ha 1).2) (min_le_left _ _)
  have hq : |a 0| ≤ 17 := abs_le.mpr ⟨by linarith only [hl,hz.1],by linarith only [hr,hz.2]⟩
  have hk : |a 1| ≤ 22 := abs_le.mpr ⟨by linarith only [ha.middle.1],by linarith only [hj]⟩
  constructor
  · have ht := mul_le_mul hq h₀ (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at ht
    linarith only [(le_abs_self _).trans ht]
  have ht := mul_le_mul hk h₁ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ht
  linarith only [(le_abs_self _).trans ht]

/-- Physical switches of the sender are absent from this test. -/
def Fits (ε : ℝ) (f : Face) (x y : ℝ) :=
  let e := edge f x y
  let a := triple f x y
  let g := (evaluate e f a).g
  |g 0| ≤ 0.06 ∧ |g 1| ≤ 0.13 ∧
    (Exact.raw f).val x y - ε ≤ score e f a

def UnitTest (ε : ℝ) :=
  ∀ f : Face, ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1, Fits ε f x y

theorem physical {ε : ℝ} (h : UnitTest ε)
    (hi : ∀ f : Face, ∀ e : Edge, f.Valid e → Admissible e →
      ε + sigma e.z + mu e.z * (e.d - Ref.delta e.z)^2 <
        (Exact.raw f).val (f.X e.z) e.Y) : PairTest := by
  intro e he f hf
  have hu := h f _ (Face.domain hf) _ he.1.band
  simp only [Fits,triple_eq he.1 hf,edge_eq he.1 hf] at hu
  have hh : |(evaluate e f (cuts e f)).g 0| ≤ 0.06 ∧ |(evaluate e f (cuts e f)).g 1| ≤ 0.13 ∧
      (Exact.raw f).val (f.X e.z) e.Y - ε ≤ score e f (cuts e f) := hu
  have ha := witness_valid he.1 hf
  rw [cuts_eq,exact_gradient he ha,score_eq he ha] at hh
  refine ⟨ha,coarse he.1 ha hh.1 hh.2.1,?_⟩
  have hg := (lt_div_iff₀ e.weight).mp
    (lt_of_lt_of_le (show sigma e.z + mu e.z*(e.d-Ref.delta e.z)^2 <
      (Exact.raw f).val (f.X e.z) e.Y - ε by linarith only [hi f e hf he.1]) hh.2.2)
  unfold Edge.base
  linarith only [hg]

#print axioms coarse
#print axioms physical
end AppendixE.Fit.Compare
