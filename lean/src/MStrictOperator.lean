import MStrictQuadratic
import MStrictExtend
import MStrictKernel
import MStrictUnique

noncomputable section
namespace MainPaper.Strict
open MeasureTheory Set MainPaper.Carry AppendixF
set_option maxHeartbeats 1600000

variable {a : ℝ} {Q T f : ℝ → ℝ}
abbrev Transform (a : ℝ) (Q T : ℝ → ℝ) := Space a Q T →L[ℝ] Hilb (R.map T)

def Realizes (A : Transform a Q T) : Prop :=
  ∀ (f : ℝ → ℝ), Test U f → ∀ (v : Space a Q T), ⇑v =ᵐ[rankMeasure a Q T] f →
    ⇑(A v) =ᵐ[obs (R.map T)] change T f

theorem Test.mono {O V : Set ℝ} (hf : Test O f) (h : O ⊆ V) :
    Test V f := ⟨hf.1,hf.2.trans h⟩

theorem Test.plus {g : ℝ → ℝ} (hf : Test U f) (hg : Test U g) : Test U (f+g) :=
  ⟨hf.1.add hg.1, (tsupport_add _ _).trans (union_subset hf.2 hg.2)⟩

namespace Regular
variable (b : Regular Q T a)
include b

theorem change_add {g : ℝ → ℝ} (hf : Test U f) (hg : Test U g) :
    change T (f + g) = change T f + change T g := by
  funext y
  change (∫ u, deriv (f + g) u * K (R.map T) (T u) y ∂R) = _
  have h (u : ℝ) : deriv (f+g) u = deriv f u + deriv g u :=
    ((hf.1.differentiable one_ne_zero u).hasDerivAt.add
      (hg.1.differentiable one_ne_zero u).hasDerivAt).deriv
  simp_rw [h,add_mul, integral_add (b.row_int hf y) (b.row_int hg y)]
  rfl

theorem extension :
    ∃ A : Transform a Q T, (∀ v, ‖A v‖ ≤ ‖v‖) ∧ Realizes A := by
  classical
  let L (f : ℝ → ℝ) : Hilb (R.map T) :=
    if h : Test U f then (b.change_mem h).toLp _ else 0
  have hl {f : ℝ → ℝ} (hf : Test U f) : ⇑(L f) =ᵐ[obs (R.map T)] change T f := by
    rw [show L f = _ from dite_eq_left hf]
    exact (b.change_mem hf).coeFn_toLp
  have ha (f g : ℝ → ℝ) (hf : Test U f) (hg : Test U g) : L (f+g) = L f + L g := by
    apply Lp.ext
    refine (hl (hf.plus hg)).trans ?_
    rw [b.change_add hf hg]
    exact ((Lp.coeFn_add _ _).trans ((hl hf).add (hl hg))).symm
  have hs (t : ℝ) (f : ℝ → ℝ) (hf : Test U f) : L (t • f) = t • L f := by
    apply Lp.ext
    refine (hl (hf.scale t)).trans ?_
    rw [change_scale T hf t]
    filter_upwards [hl hf,Lp.coeFn_smul t (L f)] with y hy hz
    rw [hz,Pi.smul_apply,Pi.smul_apply,hy]
  have hb (f : ℝ → ℝ) (hf : Test U f) : ‖L f‖ ≤ ‖(b.mem hf).toLp f‖ := by
    rw [show L f = _ from dite_eq_left hf]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [b.gain_eq (b.change_mem hf),b.energy_eq]
    exact b.contract hf
  obtain ⟨A,hA,he⟩ := extend_test (show IsOpen U from isOpen_Ioo) bounded_U b.finite
    (rank_ae a Q T) L ha hs hb
  refine ⟨A,hA,?_⟩
  intro f hf v hv
  have hv' : v = (b.mem hf).toLp f := Lp.ext (hv.trans (b.mem hf).coeFn_toLp.symm)
  rw [hv',he f hf]
  exact hl hf

variable {A : Transform a Q T} (hA : Realizes A)
include hA

theorem on_test (hf : Test U f) {v : Space a Q T} (hv : ⇑v =ᵐ[rankMeasure a Q T] f) :
    A v = (b.change_mem hf).toLp _ :=
  Lp.ext ((hA f hf v hv).trans (b.change_mem hf).coeFn_toLp.symm)

theorem test_pair (hf : Test U f) {v : Space a Q T} (hv : ⇑v =ᵐ[rankMeasure a Q T] f)
    (g : Hilb (R.map T)) :
    inner ℝ g (A v) = ∫ u in U, deriv f u * inner ℝ g (kernel (law_ne b.signal) (T u)) := by
  rw [b.on_test hA hf hv,b.pair hf g]

theorem outside (ht : StrictMonoOn T U) {α β : ℝ} (ha : 0 < α) (hab : α < β) (hb : β < 1)
    (g : Hilb (R.map T))
    (hg : ∀ v ∈ testSpace (rankMeasure a Q T) (Ioo α β), inner ℝ g (A v) = 0) (s : ℝ) :
    inner ℝ g (kernel' (law_ne b.signal) s) = 0 := by
  let B := fun t => inner ℝ g (kernel (law_ne b.signal) t)
  have hc : AnalyticOnNhd ℝ B univ := fun s _ => inner_kernel_analytic _ g s
  have ht' (f : ℝ → ℝ) (hf : Test (Ioo α β) f) : (∫ u in U, deriv f u * B (T u)) = 0 := by
    have hf' := hf.mono (show Ioo α β ⊆ U from Ioo_subset_Ioo ha.le hb.le)
    have h := (b.mem hf').coeFn_toLp
    exact (b.test_pair hA hf' h g).symm.trans (hg _ ⟨f,hf,h⟩)
  have he : B = fun _ => B 0 := funext (analytic_unique ht hc ha hab hb ht')
  have hd : HasDerivAt B (inner ℝ g (kernel' (law_ne b.signal) s)) s :=
    inner_kernel_deriv _ g s
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

end Regular
#print axioms Regular.extension
#print axioms Regular.outside
end MainPaper.Strict
