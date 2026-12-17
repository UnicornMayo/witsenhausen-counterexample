import EReferenceRadius
import XMidLaw

/-! The benchmark keeps the original choices of fixed points. The general
midpoint law supplies their regularity and the spacing comparison. -/
noncomputable section
namespace WitsExt
open Set AppendixE

def benchmark : Radius where
  R := Ref.R
  κ := 5/106
  nonneg := by norm_num
  small := by norm_num
  pos x := by unfold Ref.R Ref.f; positivity
  lip x y := by linarith only [Ref.Rlip x y]
  strict := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ hne a b ha hb hab
    exact Ref.Rconv ha hb hab hne

end WitsExt

namespace AppendixE.Ref
open Real Set
set_option maxHeartbeats 1500000

private def Contract (p : ℝ → ℝ) :=
  Continuous p ∧ 0 < p 0 ∧ ∀ x y, |p x-p y| ≤ |x-y| *5/106

private theorem solve {p : ℝ → ℝ} (hp : Contract p) : ∃ x, x = p x := by
  have h := (abs_le.mp (hp.2.2 (2*p 0) 0)).2
  rw [sub_zero,abs_of_pos (by linarith [hp.2.1] : 0 < 2*p 0)] at h
  obtain ⟨x,hx⟩ := intermediate_value_univ 0 (2*p 0) (continuous_id.sub hp.1)
    (show (0:ℝ) ∈ Set.Icc (0-p 0) (2*p 0-p (2*p 0)) from
      ⟨by linarith [hp.2.1],by linarith [hp.2.1]⟩)
  exact ⟨x,sub_eq_zero.mp hx⟩

private theorem inc {p : ℝ → ℝ} (hp : Contract p) : StrictMono (fun x => x-p x) := by
  intro x y h
  have hh := (abs_le.mp (hp.2.2 y x)).2
  rw [abs_of_pos (sub_pos.mpr h)] at hh
  dsimp
  linarith

private theorem contF (z : ℝ) : Contract (fixed z) := by
  refine ⟨by unfold fixed R f; fun_prop, ?_, ?_⟩
  · unfold fixed R f; positivity
  intro x y
  unfold fixed
  rw [add_sub_add_left_eq_sub]
  exact (Rlip _ _).trans (by rw [show -z-x-(-z-y) = -(x-y) by ring,abs_neg])

private theorem contM (m : ℝ) : Contract (byMid m) := by
  refine ⟨by unfold byMid R f; fun_prop, ?_, ?_⟩
  · unfold byMid R f; positivity
  intro x y
  unfold byMid
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (Rlip _ _) (Rlip _ _)).trans
  rw [show m-x/2-(m-y/2) = -(x-y)/2 by ring,
    show -m-x/2-(-m-y/2) = -(x-y)/2 by ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

def delta (z : ℝ) := (solve (contF z)).choose
def next (z : ℝ) := z + delta z
def ref (m : ℝ) := (solve (contM m)).choose

theorem delta_eq (z : ℝ) : delta z = fixed z (delta z) := (solve (contF z)).choose_spec
theorem ref_eq (m : ℝ) : ref m = byMid m (ref m) := (solve (contM m)).choose_spec

theorem delta_lt {z d : ℝ} : delta z < d ↔ fixed z d < d := by
  rw [← (inc (contF z)).lt_iff_lt]
  rw [sub_eq_zero.mpr (delta_eq z)]
  constructor <;> intro he <;> linarith

theorem lt_delta {z d : ℝ} : d < delta z ↔ d < fixed z d := by
  rw [← (inc (contF z)).lt_iff_lt]
  rw [sub_eq_zero.mpr (delta_eq z)]
  constructor <;> intro he <;> linarith

theorem ref_lt {m d : ℝ} : ref m < d ↔ byMid m d < d := by
  rw [← (inc (contM m)).lt_iff_lt]
  rw [sub_eq_zero.mpr (ref_eq m)]
  constructor <;> intro he <;> linarith

theorem ref_unique {m d : ℝ} (h : d = byMid m d) : d = ref m :=
  (inc (contM m)).injective (by linarith [ref_eq m])

theorem delta_unique {z d : ℝ} (h : d = fixed z d) : d = delta z :=
  (inc (contF z)).injective (by linarith [delta_eq z])

end AppendixE.Ref

namespace WitsExt
open Set AppendixE

/- The general fixed points coincide with the original choices by uniqueness. -/
theorem benchmark_delta : benchmark.delta = Ref.delta :=
  funext fun z => Ref.delta_unique (benchmark.delta_eq z)

theorem benchmark_succ : benchmark.succ = Ref.next := by
  funext z
  change z + benchmark.delta z = z + Ref.delta z
  rw [benchmark_delta]

theorem benchmark_ref : benchmark.ref = Ref.ref :=
  funext fun m => Ref.ref_unique (benchmark.ref_eq m)

theorem benchmark_comparison (z d : ℝ) :
    |d-Ref.ref (z+d/2)| ≤ (1+5/106)*|d-Ref.delta z| := by
  have h := benchmark.comparison z d
  rwa [benchmark_ref,benchmark_delta] at h

end WitsExt

namespace AppendixE.Ref
open Real Set
open WitsExt

theorem midpoint (z : ℝ) : ref (z+delta z/2) = delta z :=
  by rw [← benchmark_ref, ← benchmark_delta]; exact benchmark.midpoint z

theorem onto (m : ℝ) : ∃ z, z + delta z/2 = m :=
  by rw [← benchmark_delta]; exact benchmark.onto m

theorem ref_even (m : ℝ) : ref (-m) = ref m :=
  by rw [← benchmark_ref]; exact benchmark.even m

theorem ref_lip (x y : ℝ) : |ref x-ref y| ≤ 10/106*|x-y| :=
  by
    rw [← benchmark_ref, show (10:ℝ)/106 = 2*benchmark.κ by
      change (10:ℝ)/106 = 2*(5/106); norm_num]
    exact benchmark.ref_lip x y

theorem ref_strict : StrictConvexOn ℝ univ ref :=
  by rw [← benchmark_ref]; exact benchmark.ref_strict

theorem comparison (z d : ℝ) :
    |d-ref (z+d/2)| ≤ (1+5/106)*|d-delta z| :=
  benchmark_comparison z d

theorem defining (z : ℝ) :
    next z - R (-(next z)) = z + R z ∧ ref ((z+next z)/2) = next z - z := by
  have h := delta_eq z
  unfold fixed at h
  unfold next
  rw [show -(z+delta z) = -z-delta z by ring,show (z+(z+delta z))/2=z+delta z/2 by ring,
    midpoint]
  constructor <;> linarith

#print axioms defining
#print axioms ref_strict
#print axioms ref_lip
#print axioms comparison
end AppendixE.Ref
