import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-! A finite family of continuous convex losses on a real Hilbert space
has a closed set of attainable upper budgets if all joint sublevel sets are
bounded. No separability of the Hilbert space is needed. -/
noncomputable section
namespace MainPaper.Budget
open Set NormedSpace InnerProductSpace
set_option maxHeartbeats 2000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz representation supplies the required reflexivity. -/
theorem bidual_onto : Function.Surjective (inclusionInDoubleDualWeak ℝ H) := by
  intro F
  let d : H →L[ℝ] StrongDual ℝ H := (toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let G := (WeakDual.toStrongDual F).comp d
  refine ⟨toWeakSpace ℝ H ((toDual ℝ H).symm G),?_⟩
  apply WeakDual.toStrongDual.injective
  ext p
  obtain ⟨z,rfl⟩ := (toDual ℝ H).surjective p
  change (toDual ℝ H z) ((toDual ℝ H).symm G) = G z
  rw [toDual_apply_apply,real_inner_comm,toDual_symm_apply]

theorem weak_compact {s : Set H} (hb : Bornology.IsBounded s)
    (hc : IsClosed s) (hv : Convex ℝ s) :
    IsCompact (toWeakSpace ℝ H '' s) ∧ IsClosed (toWeakSpace ℝ H '' s) := by
  have he : closure (toWeakSpace ℝ H '' s) = toWeakSpace ℝ H '' s := by
    rw [← hv.toWeakSpace_closure ℝ,hc.closure_eq]
  refine ⟨?_,isClosed_of_closure_subset he.subset⟩
  rw [← he]
  apply NormedSpace.isCompact_closure_of_isBounded
  · rw [preimage_image_eq _ (toWeakSpace ℝ H).injective]
    exact hb
  · exact fun F _ => bidual_onto F

theorem closed_budgets {ι : Type*} [Fintype ι] (f : ι → H → ℝ) (hc : ∀ i, Continuous (f i))
    (hv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hb : ∀ x : ι → ℝ, Bornology.IsBounded {g : H | ∀ i, f i g ≤ x i}) :
    IsClosed {x : ι → ℝ | ∃ g : H, ∀ i, f i g ≤ x i} := by
  apply isClosed_of_closure_subset
  intro x hx
  let S := fun ε : Ioi (0:ℝ) => {g : H | ∀ i, f i g ≤ x i + ε}
  let T := fun ε : Ioi (0:ℝ) => toWeakSpace ℝ H '' S ε
  have hK (ε : Ioi (0:ℝ)) : IsCompact (T ε) ∧ IsClosed (T ε) := by
    apply weak_compact (s:=S ε) (hb (fun i => x i + ε))
    · rw [show S ε = ⋂ i, {g : H | f i g ≤ x i + ε} by ext; simp [S]]
      exact isClosed_iInter fun i => isClosed_le (hc i) continuous_const
    · rw [show S ε = ⋂ i, {g : H | f i g ≤ x i + ε} by ext; simp [S]]
      apply convex_iInter
      intro i
      simpa only [mem_univ,true_and] using (hv i).convex_le (x i + ε)
  have hn (ε : Ioi (0:ℝ)) : (T ε).Nonempty := by
    obtain ⟨y,⟨g,hg⟩,hy⟩ := Metric.mem_closure_iff.mp hx ε ε.property
    apply image_nonempty.mpr
    refine ⟨g,fun i => (hg i).trans ?_⟩
    have hi := (dist_pi_lt_iff ε.property).mp hy i
    rw [Real.dist_eq,abs_lt] at hi
    linarith only [hi.1]
  have hD : Directed (· ⊇ ·) T := by
    have hsub (ε δ : Ioi (0:ℝ)) (h : ε ≤ δ) : T ε ⊆ T δ :=
      image_mono (fun _ hg i => (hg i).trans (add_le_add_right (show (ε : ℝ) ≤ (δ : ℝ) from h) (x i)))
    exact fun ε δ => ⟨min ε δ,hsub _ _ (min_le_left _ _),hsub _ _ (min_le_right _ _)⟩
  have : Nonempty (Ioi (0:ℝ)) := ⟨⟨1,show (0 : ℝ) < 1 from one_pos⟩⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hD hn (fun ε => (hK ε).1) (fun ε => (hK ε).2)
  refine ⟨(toWeakSpace ℝ H).symm z,fun i => le_of_forall_pos_le_add ?_⟩
  intro ε hε
  obtain ⟨g,hg,rfl⟩ := mem_iInter.mp hz (⟨ε,hε⟩ : Ioi (0:ℝ))
  rw [LinearEquiv.symm_apply_apply]
  exact hg i

#print axioms bidual_onto
#print axioms weak_compact
#print axioms closed_budgets
end MainPaper.Budget
