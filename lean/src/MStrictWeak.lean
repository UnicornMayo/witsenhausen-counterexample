import MStrictPrimitive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Annihilation against all derivatives of compactly supported C¹ tests
forces a locally integrable function to be constant on interior intervals. -/
noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry
set_option maxHeartbeats 1500000

variable {α a b β : ℝ}

private theorem anchor (hab : a < b) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∉ Ioo a b, g x = 0) ∧
      Integrable g ∧ (∫ x, g x) ≠ 0 := by
  let g := fun x => max 0 (min (x-a) (b-x))
  have hc : Continuous g := by unfold g; fun_prop
  have hs (x : ℝ) (hx : x ∉ Ioo a b) : g x = 0 := by
    unfold g
    apply max_eq_left
    by_contra! h
    have h' := lt_min_iff.mp h
    exact hx ⟨sub_pos.mp h'.1, sub_pos.mp h'.2⟩
  have hk : HasCompactSupport g := by
    apply (isCompact_Icc (a := a) (b := b)).of_isClosed_subset (isClosed_tsupport g)
    apply closure_minimal (s := Function.support g) _ isClosed_Icc
    exact fun x hx => Ioo_subset_Icc_self (show x ∈ Ioo a b from by_contra fun h => hx (hs x h))
  obtain ⟨x,hx,hy⟩ := exists_between hab
  have hx' : 0 < g x :=
    lt_of_lt_of_le (lt_min (sub_pos.mpr hx) (sub_pos.mpr hy)) (le_max_right _ _)
  refine ⟨g,hc,hs,hc.integrable_of_hasCompactSupport hk,?_⟩
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hk
    (fun _ => le_max_left _ _) hx'.ne').ne'

private theorem product_int {B f : ℝ → ℝ} (hi : IntegrableOn B (Icc a b))
    (hf : Continuous f) (hs : ∀ x ∉ Ioo a b, f x = 0) :
    Integrable (fun x => f x * B x) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hf.continuousOn
  have he : IntegrableOn (fun x => f x * B x) (Icc a b) := by
    apply Integrable.bdd_mul (c := C) hi hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hC x hx
  exact he.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [hs x (fun h => hx (Ioo_subset_Icc_self h)), zero_mul]

theorem weak_const {B : ℝ → ℝ} (ha : α < a) (hab : a < b) (hb : b < β)
    (hU : Ioo α β ⊆ U) (hi : IntegrableOn B (Icc a b))
    (ht : ∀ h : ℝ → ℝ, Test (Ioo α β) h → (∫ u in U, deriv h u * B u) = 0) :
    ∃ c : ℝ, ∀ᵐ u, u ∈ Ioo a b → B u = c := by
  obtain ⟨g,hg,hgs,hgi,hgz⟩ := anchor hab
  let c := (∫ x, g x * B x) / (∫ x, g x)
  refine ⟨c,?_⟩
  have hi' : IntegrableOn (fun x => B x - c) (Ioo a b) :=
    (hi.sub (integrableOn_const (C := c) measure_Icc_lt_top.ne)).mono_set Ioo_subset_Icc_self
  suffices hh : ∀ᵐ u, u ∈ Ioo a b → B u - c = 0 from
    hh.mono fun u h hu => sub_eq_zero.mp (h hu)
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi'.locallyIntegrableOn
  intro f hf hfk hfs
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfk
  have hs (x : ℝ) (hx : x ∉ Ioo a b) : f x = 0 :=
    by_contra fun h => hx (hfs (subset_tsupport f h))
  let d := (∫ x, f x) / (∫ x, g x)
  let w := fun x => f x - d * g x
  have hw (x : ℝ) (hx : x ∉ Ioo a b) : w x = 0 := by simp [w,hs x hx,hgs x hx]
  have hz : (∫ x, w x) = 0 := by
    unfold w
    rw [integral_sub hfi (hgi.const_mul d),integral_const_mul, show d = _ / _ from rfl,
      div_mul_cancel₀ _ hgz,sub_self]
  obtain ⟨H,hH,hdH⟩ := primitive (f := w) ha hab hb (hf.continuous.sub (hg.const_mul d)) hw hz
  have h := ht H hH
  rw [hdH,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [hw x (fun hx' => hx (hU ⟨ha.trans hx'.1,hx'.2.trans hb⟩)), zero_mul])] at h
  simp only [w,sub_mul,mul_assoc d] at h
  rw [integral_sub (product_int hi hf.continuous hs) ((product_int hi hg hgs).const_mul d),
    integral_const_mul] at h
  simp only [smul_eq_mul,mul_sub]
  rw [integral_sub (product_int hi hf.continuous hs) (hfi.mul_const c),integral_mul_const]
  exact (show (∫ x, f x * B x) - (∫ x, f x) * c =
    (∫ x, f x * B x) - d * (∫ x, g x * B x) by unfold c d; ring).trans h

#print axioms weak_const
end MainPaper.Strict
