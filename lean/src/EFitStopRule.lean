import EFitProjection

/-! The affine stopping comparison with arbitrary legal weight. The
early and late terminal policies use exactly the functions in Price. -/
noncomputable section
namespace AppendixE.Fit.Stop
open Real MeasureTheory Set AppendixA AppendixD AppendixD.Bayes
set_option maxHeartbeats 2700000
set_option maxRecDepth 6500

def earlyH (z r : ℝ) := 5.145+0.052*z+(0.277+0.0008*z)*r
def lateH (r : ℝ) := 7.695+0.23*(r-3.50)
def weight (H X : ℝ) := 0.08*max (H-0.03-X) 0
def first (H X : ℝ) :=
  min (0.17+0.04*max (H-X) 0 ^ 2) (0.04*max (7.93-X) 0 ^ 2)
def last (H X : ℝ) := max (H-0.21/0.16-X) 0
def debit (z p : ℝ) := 0.014*max (G p-G (z-3.18)) 0
def earlyA (z q : ℝ) := (∫ x in Ici q, weight (earlyH z (q-z)) (x-z) ∂source)/0.38

def Supports (m a h P A : ℝ) := ∀ t : ℝ, 3.80 ≤ t → 0 < P+A*(h-t) →
  ∃ L : ℝ, 0.375*t/2 ≤ L ∧ L ≤ log (m/a)-0.0107/2 ∧ P+A*(h-t) ≤ lowerBinary t L

structure Feasible (z p q a H P A : ℝ) : Prop where
  pos : 0 < a
  choice : ∃ h, h ≤ H ∧ A*a*(H-h) ≤ debit z p ∧ Supports (mass p q) a h P A

variable {S g : ℝ → ℝ} {z p q y x a A P h H X t r : ℝ}

theorem supported (hs : Response S g) (hr : Retained S g y p q z) (ha : 0 < a)
    (hb : Supports (mass p q) a h P A) (ht : 3.80 ≤ t) :
    P+A*(h-t) ≤ share S g p q/a + risk g (z+t) := by
  rcases _root_.le_total (P+A*(h-t)) 0 with hn|hn
  · exact hn.trans (add_nonneg (div_nonneg (share_nonneg _ _ _ _) ha.le) (risk_nonneg _ _))
  rcases hn.eq_or_lt with h₀|h₀
  · rw [←h₀]; exact add_nonneg (div_nonneg (share_nonneg _ _ _ _) ha.le) (risk_nonneg _ _)
  obtain ⟨L,hl,hu,hb⟩ := hb t ht h₀
  exact hb.trans (actual_binary hs hr ha ht hl hu)

theorem weighted {E R w : ℝ} (hA : 0 < A) (hw : 0 ≤ w) (hw' : w ≤ A)
    (he : P ≤ E) (hb : P+A*(h-t) ≤ R+E) :
    P+w*(H-X)-w^2/0.16 ≤
      0.04*(t-X)^2+E+w*(H-h+R/A) := by
  rw [show w^2/0.16=6.25*w^2 by ring]
  apply le_of_mul_le_mul_left _ hA
  have ht : A*(w*(R/A))=w*R := by field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left hb hw,mul_nonneg hA.le (sq_nonneg (t-X-12.5*w)),ht]

theorem weight_bound (hz : z ∈ Icc 7.30 17) (hr : 2.16 ≤ r) (hx : r ≤ X) :
    weight (earlyH z r) X ∈ Icc 0 0.38 := by
  unfold weight earlyH
  refine ⟨mul_nonneg (by norm_num) (le_max_right _ _),?_⟩
  have hh : 5.145+0.052*z+(0.277+0.0008*z)*r-0.03-X ≤ 4.75 := by
    linarith only [hr,hx,hz.2,mul_le_mul_of_nonneg_right hz.2 (show 0 ≤ r by linarith)]
  exact (mul_le_mul_of_nonneg_left (max_le hh (by norm_num))
    (by norm_num : 0 ≤ (0.08:ℝ))).trans (by norm_num)

theorem weight_gap (H X : ℝ) :
    0.04*max (H-X) 0 ^ 2 ≤
    weight H X*(H-X)-(weight H X)^2/0.16+0.000036 := by
  unfold weight
  rcases _root_.le_total (H-0.03-X) 0 with h|h
  · rw [max_eq_right h]
    have hm := pow_le_pow_left₀ (le_max_right (H-X) 0)
      (max_le (show H-X ≤ 0.03 by linarith) (by norm_num)) 2
    linarith only [hm]
  rw [max_eq_left h,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

theorem first_point (hs : Response S g) (hr : Retained S g y p q z)
    (he : Last S g y q z) (hz : z < 17) (hu : 2.16 ≤ q-z) (hx : q < x)
    (ha : 0 < a) (hc : h ≤ earlyH z (q-z)) (hb : Supports (mass p q) a h 0.17 0.38) :
    first (earlyH z (q-z)) (x-z) ≤ cost g x (S x) + 0.000036 +
      weight (earlyH z (q-z)) (x-z) * (earlyH z (q-z)-h+share S g p q/a/0.38) := by
  have hw := weight_bound ⟨he.mean.1,hz.le⟩ hu (show q-z ≤ x-z by linarith)
  rcases lt_or_ge (risk g (S x)) 0.17 with hl|hl
  · have hl' := he.failed hz x hx hl
    rw [max_comm] at hl'
    apply (min_le_right _ _).trans
    have hq := mul_nonneg hw.1 (add_nonneg (sub_nonneg.mpr hc)
      (div_nonneg (div_nonneg (share_nonneg S g p q) ha.le) (by norm_num : 0 ≤ (0.38:ℝ))))
    linarith only [hq,hl']
  have hh := supported hs hr ha hb (show 3.80 ≤ S x-z by linarith only [he.discarded x hx])
  rw [add_sub_cancel] at hh
  have ht := weighted (hA:=by norm_num) hw.1 hw.2 hl hh (H:=earlyH z (q-z)) (X:=x-z)
  apply (min_le_left _ _).trans
  unfold cost
  linarith only [ht,weight_gap (earlyH z (q-z)) (x-z)]

theorem last_point (hs : Response S g) (hr : Retained S g y p q z)
    (he : Last S g y q z) (hx : q < x)
    (ha : 0 < a) (hc : h ≤ lateH (q-z)) (hb : Supports (mass p q) a h 0 0.21) :
    0.21*last (lateH (q-z)) (x-z) ≤ cost g x (S x) +
      0.21*(lateH (q-z)-h+share S g p q/a/0.21) := by
  have hh := supported hs hr ha hb (show 3.80 ≤ S x-z by linarith only [he.discarded x hx])
  rw [add_sub_cancel] at hh
  have ht := weighted (hA:=by norm_num) (w:=0.21) (by norm_num) le_rfl (risk_nonneg _ _) hh
    (H:=lateH (q-z)) (X:=x-z)
  unfold last cost
  rcases _root_.le_total (lateH (q-z)-0.21/0.16-(x-z)) 0 with hn|hn
  · rw [max_eq_right hn,mul_zero]
    have hi := share_nonneg S g p q
    have hj := risk_nonneg g (S x)
    have hk := sub_nonneg.mpr hc
    positivity
  rw [max_eq_left hn]
  linarith only [ht]

#print axioms first_point
#print axioms last_point
end AppendixE.Fit.Stop
