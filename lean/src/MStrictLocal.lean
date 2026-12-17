import MStrictOperator
import MStrictInverse
import MStrictParts
import MStrictGap

noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry
set_option maxHeartbeats 1600000

theorem surround {I : Set ℝ} (hI : IsCompact I) (hi : I ⊆ U) :
    ∃ α β : ℝ, α ∈ U ∧ β ∈ U ∧ α < β ∧ I ⊆ Ioo α β := by
  rcases I.eq_empty_or_nonempty with h|h
  · subst I
    exact ⟨1/3,2/3,by norm_num [U],by norm_num [U],by norm_num,empty_subset _⟩
  obtain ⟨l,hl⟩ := hI.exists_isLeast h
  obtain ⟨r,hr⟩ := hI.exists_isGreatest h
  obtain ⟨α,hα,hαl⟩ := exists_between (hi hl.1).1
  obtain ⟨β,hβr,hβ⟩ := exists_between (hi hr.1).2
  have hab := hαl.trans (lt_of_le_of_lt (hl.2 hr.1) hβr)
  exact ⟨α,β,⟨hα,hab.trans hβ⟩,⟨hα.trans hab,hβ⟩,hab,
    fun _ hx => ⟨hαl.trans_le (hl.2 hx),(hr.2 hx).trans_lt hβr⟩⟩

theorem test_orthogonal (m : Measure ℝ) {α β : ℝ} :
    ∀ v ∈ testSpace m (Ioo α β), ∀ w ∈ testSpace m (Ioo 0 α), inner ℝ v w = 0 := by
  rintro v ⟨f,hf,he⟩ w ⟨g,hg,he'⟩
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [he,he'] with x hx hy
  rw [hx,hy]
  by_cases h : x ∈ tsupport f
  · have h' : x ∉ tsupport g := fun h' => (hf.2 h).1.not_ge (hg.2 h').2.le
    simp [image_eq_zero_of_notMem_tsupport h']
  simp [image_eq_zero_of_notMem_tsupport h]

variable {a α β : ℝ} {Q T f : ℝ → ℝ}
namespace Regular
variable (b : Regular Q T a) {A : Transform a Q T} (hA : Realizes A)
include b hA

theorem pair_parts (ha : α ∈ U) (hb : β ∈ U) (hab : α < β)
    (hf : Test (Ioo α β) f) {v : Space a Q T}
    (hv : ⇑v =ᵐ[rankMeasure a Q T] f) (g : Hilb (R.map T)) :
    inner ℝ g (A v) =
      -∫ s in Ioc (T α) (T β), f (r T s) * inner ℝ g (kernel' (law_ne b.signal) s) := by
  rw [b.test_pair hA (hf.mono (Ioo_subset_Ioo ha.1.le hb.2.le)) hv]
  exact parts b.ordered b.right b.signal ha hb hab hf
    (continuous_const.inner (kernel'_continuous _)) (inner_kernel_deriv _ g)

theorem local_bound (ht : StrictMonoOn T U) (hn : ∀ v, ‖A v‖ ≤ ‖v‖)
    {I : Set ℝ} (hI : IsCompact I) (hi : I ⊆ U) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ v : Space a Q T,
      (∀ᵐ u ∂rankMeasure a Q T, u ∉ I → v u = 0) → ‖A v‖^2 ≤ ρ * ‖v‖^2 := by
  obtain ⟨α,β,ha,hb,hab,hs⟩ := surround hI hi
  obtain ⟨C,hC,hbnd⟩ := b.inverse_bound ha hb hab
  let m := rankMeasure a Q T
  let K := kernel' (law_ne b.signal) '' Icc (T α) (T β)
  have hk : IsCompact K := kernel'_compact _ isCompact_Icc
  have ho : ∀ k ∈ K, ∀ g : Hilb (R.map T),
      (∀ h ∈ testSpace m (Ioo 0 α), inner ℝ g (A h) = 0) → inner ℝ g k = 0 := by
    rintro _ ⟨s,_,rfl⟩ g hg
    exact b.outside hA ht (show 0 < α/2 by linarith [ha.1])
      (show α/2 < α by linarith [ha.1]) ha.2 g (fun h hh => by
        obtain ⟨j,hj,he⟩ := hh
        exact hg h ⟨j,hj.mono (Ioo_subset_Ioo (by linarith [ha.1]) le_rfl),he⟩) s
  have hv : ∀ v ∈ testSpace m (Ioo α β), ∀ M : ℝ, 0 ≤ M →
      (∀ k ∈ K, |inner ℝ (A v) k| ≤ M) → ‖A v‖^2 ≤ C * ‖v‖ * M := by
    rintro v ⟨f,hf,he⟩ M hM hh
    have hf' := hf.mono (show Ioo α β ⊆ U from Ioo_subset_Ioo ha.1.le hb.2.le)
    have h := hbnd f (b.mem hf') hf.1.continuous.measurable
      (fun s => inner ℝ (A v) (kernel' (law_ne b.signal) s)) M
      (continuous_const.inner (kernel'_continuous _)) hM (fun s hs => hh _ ⟨s,hs,rfl⟩)
    have he' : (b.mem hf').toLp f = v := Lp.ext ((b.mem hf').coeFn_toLp.trans he.symm)
    rw [he'] at h
    rw [← real_inner_self_eq_norm_sq,b.pair_parts hA ha hb hab hf he]
    exact (neg_le_abs _).trans h
  obtain ⟨ρ,hρ,hρ',hr⟩ := gap A (testSpace m (Ioo 0 α)) (testSpace m (Ioo α β))
    hn (test_orthogonal m) hk ho hC hv
  refine ⟨ρ,hρ,hρ',fun v hv => hr v ?_⟩
  have hsub : Ioo α β ⊆ U := Ioo_subset_Ioo ha.1.le hb.2.le
  apply mem_testClosure isOpen_Ioo (bounded_U.subset hsub)
    (fun h k => b.finite h (k.trans hsub))
  filter_upwards [hv] with u hu
  exact fun h => hu (fun h' => h (hs h'))

end Regular
#print axioms Regular.pair_parts
#print axioms Regular.local_bound
end MainPaper.Strict
