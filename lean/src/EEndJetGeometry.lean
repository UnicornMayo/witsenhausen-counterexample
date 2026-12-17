import EEndJetBasic

/-! The implicit nominal neighbor is enclosed by evaluating the
defining equation at a trial polynomial and dividing by 0.95. -/
noncomputable section
namespace AppendixE.End.Table.Jet
open Real AppendixE.End.Ref
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {t x : ℝ} {j : Jet}

theorem Good.radius (ht : |t| ≤ 1) (h : j.Good t x) :
    j.radius.Good t (R x) := by
  have hc : (Jet.decimal 224400000).Good t 2.244 := by
    convert Good.decimal 224400000 t using 1;norm_num
  have hb : (Jet.decimal 680000000).Good t 6.8 := by
    convert Good.decimal 680000000 t using 1;norm_num
  have he : (Jet.decimal 500000000).Good t 5 := by
    convert Good.decimal 500000000 t using 1;norm_num
  have hf : (Jet.decimal 10600000000).Good t 106 := by
    convert Good.decimal 10600000000 t using 1;norm_num
  have hv : (unit 1).Good t 1 := by simpa using good_unit 1 t
  exact hc.add ((hv.add (((((h.add hb).mul ht he).div ht hf).sq ht))).sqrt ht)

theorem Good.left (ht : |t| ≤ 1) (h : j.Good t x) :
    j.left.Good t (AppendixE.End.Ref.left x) := h.sub (h.neg.radius ht)

theorem Good.right (ht : |t| ≤ 1) (h : j.Good t x) :
    j.right.Good t (AppendixE.End.Ref.right x) := h.add (h.radius ht)

theorem separation (x y : ℝ) :
    0.95*|N x-y| ≤ |AppendixE.End.Ref.right x-AppendixE.End.Ref.left y| := by
  have h₁ := AppendixE.Ref.Rlip (-N x) (-y)
  simp only [←radius_eq,show -N x- -y= -(N x-y) by ring,abs_neg] at h₁
  rw [←step]
  unfold AppendixE.End.Ref.left
  have h₂ := abs_add_le (N x-R (-N x)-(y-R (-y))) (R (-N x)-R (-y))
  rw [show N x-R (-N x)-(y-R (-y))+(R (-N x)-R (-y)) = N x-y by ring] at h₂
  linarith only [h₁,h₂,abs_nonneg (N x-y)]

theorem Good.next (ht : |t| ≤ 1) (h : j.Good t x) (g : Guess) :
    (j.next g).Good t (N x) := by
  apply residual_good ht (h.right ht) ((guess g t).left ht)
  intro _ _ _
  rw [←abs_pos_right scale_pos',show ((↑(95*10^44:ℤ)):ℝ)=0.95*S by norm_num [S]]
  linarith only [mul_le_mul_of_nonneg_right (separation x (g.real t)) scale_pos'.le]

#print axioms Good.next
end AppendixE.End.Table.Jet
