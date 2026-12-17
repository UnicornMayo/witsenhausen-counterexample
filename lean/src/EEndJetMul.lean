import EEndJetProof

/-! The multiplication discards powers three and four with an exact
coefficient bound. The division uses the residual, so that rounding
in the proposed quotient polynomial cannot invalidate the test. -/
noncomputable section
namespace AppendixE.End.Table.Jet
open Real
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

variable {x y t : ℝ} {j k : Jet}

theorem combined {x y a b : ℝ} (h : |x| ≤ a) (g : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add h g)

theorem product {x y a b : ℝ} (h : |x| ≤ a) (g : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

theorem side_pow (x : ℝ) (ht : |t| ≤ 1) (n : ℕ) : |x*t^n| ≤ |x| :=
  side _ _ (by rw [abs_pow];simpa using pow_le_pow_left₀ (abs_nonneg _) ht n)

def poly (j k : Jet) (t : ℝ) :=
  ((↑(j.a*k.a):ℝ)+(↑(j.a*k.b+j.b*k.a):ℝ)*t+(↑(j.a*k.c+j.b*k.b+j.c*k.a):ℝ)*t^2)

theorem approximate (ht : |t| ≤ 1) (h : j.Fits t x) (g : k.Fits t y) :
    |x*S*(y*S)-poly j k t| ≤ (prodErr j k:ℝ) := by
  have ha := product (h.mag ht) (show |y*S-k.val t| ≤ (k.e:ℝ) from g)
  have hb := product (val_bound k ht) (show |x*S-j.val t| ≤ (j.e:ℝ) from h)
  have hc := side_pow (↑(j.b*k.c+j.c*k.b):ℝ) ht 3
  have hd := side_pow (↑(j.c*k.c):ℝ) ht 4
  refine le_trans (le_of_eq ?_) ((combined (combined (combined ha hb) hc) hd).trans_eq ?_)
  · congr 1
    unfold poly val
    push_cast
    ring
  simp only [prodErr,Int.cast_add,Int.cast_mul,abs_eq]

theorem truncate (ht : |t| ≤ 1) (j k : Jet) :
    |poly j k t-(j.mul k).val t*S| ≤ 3*S := by
  have ha := div_bound (j.a*k.a) S scale_pos
  have hb := side_pow _ ht 1 |>.trans (div_bound (j.a*k.b+j.b*k.a) S scale_pos)
  have hc := side_pow _ ht 2 |>.trans (div_bound (j.a*k.c+j.b*k.b+j.c*k.a) S scale_pos)
  refine le_trans (le_of_eq ?_) ((combined (combined ha hb) hc).trans_eq ?_)
  · congr 1
    unfold poly val mul
    ring
  ring

theorem abs_pos_right {u v : ℝ} (hv : 0 < v) : |u| *v=|u*v| := by rw [abs_mul,abs_of_pos hv]

theorem Good.mul (ht : |t| ≤ 1) (h : j.Good t x) (g : k.Good t y) :
    (j.mul k).Good t (x*y) := by
  intro hs
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  have hh := combined (approximate ht (h h₁) (g h₂)) (truncate ht j k)
  unfold Fits
  apply le_of_mul_le_mul_right _ scale_pos'
  rw [abs_pos_right scale_pos']
  refine le_trans (le_of_eq ?_) (hh.trans ?_)
  · congr 1;ring
  simp only [Jet.mul,Int.cast_add,Int.cast_ofNat]
  linarith only [ceil_bound (prodErr j k) S scale_pos]

theorem Good.div (ht : |t| ≤ 1) (h : j.Good t x) (g : k.Good t y) :
    (j.div k).Good t (x/y) := by
  intro hs
  simp only [Jet.div,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨h₁,h₂⟩,hk⟩ := hs
  let f := (j.div k).mid
  let v := f.val t/S
  have hf : f.Good t v := good_mid (j.div k) t
  have he : (j.sub (f.mul k)).Fits t (x-v*y) := (h.sub (hf.mul ht g)) (by
    simp only [Jet.sub,Jet.mul,f,mid,h₁,h₂,Bool.and_true])
  have hl := (g h₂).lo ht
  have hp : (0:ℝ) < (k.lo:ℝ) := by exact_mod_cast hk
  have hy : 0 < y := pos_of_mul_pos_left (hp.trans_le hl) scale_pos'.le
  have hv : |x/y*S-(j.div k).val t| *k.lo ≤ |(x-v*y)*S| *S := by
    apply le_trans (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    apply le_of_eq
    rw [abs_pos_right (mul_pos hy scale_pos'),abs_pos_right scale_pos']
    congr 1
    unfold v
    rw [show f.val t=(j.div k).val t from rfl]
    have hd := scale_pos'
    field_simp
  apply le_of_mul_le_mul_right _ hp
  apply le_trans hv
  apply le_trans (mul_le_mul_of_nonneg_right (he.mag ht) scale_pos'.le)
  have hh := ceil_bound ((j.sub (f.mul k)).mag*S) k.lo hk
  rw [Int.cast_mul,←Int.cast_one (R:=ℝ),←Int.cast_add] at hh
  exact hh

#print axioms Good.mul
#print axioms Good.div
end AppendixE.End.Table.Jet
