import EScalarSquare

/-! E.10. Recover the switch prices directly from the normalized square.
In particular the coordinates p,q,s of a realized edge are never needed. -/
noncomputable section
namespace WitsExt.Chart
open Set AppendixE AppendixE.Fit.Compare AppendixE.Price
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {e : Edge} {f : Face}

theorem of_admissible (h : Admissible e) : Exact.Square.Band e :=
  ⟨h.within.mean,⟨le_trans (by norm_num : (5.67:ℝ) ≤ 5.8) h.within.gap.1,
    h.within.gap.2⟩,h.width,h.band⟩

theorem band_of_gap (hf : f.Valid e) (hd : e.d ∈ Icc e.floor 8.26) :
    Exact.Square.Band e := by
  have hz : e.z ∈ Icc (-3.75) 17 := by
    cases f <;> simp only [Face.Valid,Face.lo,Face.hi,mem_Icc] at hf <;>
      constructor <;> linarith only [hf.1,hf.2]
  have hr := floor_range hz
  have hw : 0 < e.width := by
    unfold Edge.width
    linarith only [hr.2]
  exact ⟨hz,⟨hr.1.trans hd.1,hd.2⟩,hw,affine_unit hd (by linarith only [hr.2])⟩

theorem normalized_edge (he : Exact.Square.Band e) (hf : f.Valid e) :
    edge f (f.X e.z) e.Y = ⟨0,0,0,e.z,e.w⟩ := by
  have hs : 8.26-e.width=e.center := by rw [Edge.width,Edge.center];ring
  have hd : distance f e.z e.Y=e.d := by
    rw [distance,floor_eq hf]
    change (8.26-e.width)+e.width*e.Y=e.d
    rw [hs,Edge.Y,mul_div_cancel₀ _ he.width.ne',add_sub_cancel]
  simp only [edge,mean_eq,hd,Edge.d,add_sub_cancel]

theorem normalized_cuts (he : Exact.Square.Band e) (hf : f.Valid e) :
    triple f (f.X e.z) e.Y = cuts e f := by
  simp only [triple,normalized_edge he hf];rfl

/-- Both left and middle denominators are positive. The third charge
uses a constant denominator. -/
theorem coarse_denoms {a g : Cuts} (hz : e.z ∈ Icc (-3.75) 17) (ha : e.Box a)
    (h₀ : |g 0| ≤ 0.06) (h₁ : |g 1| ≤ 0.13) : Denoms a g := by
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

theorem estimated (h : GaussianComparison) (he : Exact.Square.Band e) (hf : f.Valid e) :
    let a := reference e (witness e f) f
    let g := (evaluate e f a).g
    |g 0| ≤ 0.06 ∧ |g 1| ≤ 0.13 ∧
      sigma e.z + mu e.z * (e.d-Ref.delta e.z)^2 < score e f a := by
  have hu := h f _ (Face.domain hf) _ he.band
  simp only [Fits,normalized_cuts he hf,normalized_edge he hf] at hu
  have hh : |(evaluate e f (cuts e f)).g 0| ≤ 0.06 ∧ |(evaluate e f (cuts e f)).g 1| ≤ 0.13 ∧
      (Exact.raw f).val (f.X e.z) e.Y - tolerance ≤ score e f (cuts e f) := hu
  rw [cuts_eq] at hh
  exact ⟨hh.1,hh.2.1,lt_of_lt_of_le (by linarith only [square_margin f e hf he]) hh.2.2⟩

#print axioms band_of_gap
#print axioms estimated
end WitsExt.Chart
