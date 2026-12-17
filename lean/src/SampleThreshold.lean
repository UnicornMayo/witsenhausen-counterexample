import SampleGrowth

/-! Correspondence between four integer comparisons and the two
Gaussian sample floor inequalities. -/
namespace SampleNat

def valid (A : Bool) (u v m n N : ℚ) (a : ℤ) : Prop :=
  0 < a ∧ 0 < u ∧ 0 < v ∧
  (a:ℚ)*(1/u + if A then 1/v else 0)*BinaryBox.qHi ≤ N ∧
  N < ((a:ℚ)+1)*(m + if A then n else 0)*BinaryBox.qLo

lemma qLo_eq : BinaryBox.qLo = (piLo:ℚ)/base := by norm_num [BinaryBox.qLo,piLo,base]
lemma qHi_eq : BinaryBox.qHi = (piHi:ℚ)/base := by norm_num [BinaryBox.qHi,piHi,base]

lemma test_valid {p d u v m n a b : ℕ} (hd : 0 < d)
    (h : test p d u v m n a b = true) :
    valid true ((u:ℚ)/scale) ((v:ℚ)/scale) ((m:ℚ)/scale) ((n:ℚ)/scale) ((p:ℚ)/d) a ∧
    valid false ((u:ℚ)/scale) ((v:ℚ)/scale) ((m:ℚ)/scale) ((n:ℚ)/scale) ((p:ℚ)/d) b := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hu⟩,hv⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  have hs := scale_pos
  have hc : 0 < (base:ℚ) := by norm_num [base]
  refine ⟨⟨by exact_mod_cast ha, by positivity, by positivity, ?_, ?_⟩,
    ⟨by exact_mod_cast hb, by positivity, by positivity, ?_, ?_⟩⟩
  · have hr : (a:ℚ)*scale*(u+v)*piHi*d ≤ (p:ℚ)*u*v*base := by exact_mod_cast h1
    simp only [Int.cast_natCast, ite_true, qHi_eq]
    field_simp
    linarith only [hr]
  · have hr : (p:ℚ)*scale*base < ((a:ℚ)+1)*(m+n)*piLo*d := by exact_mod_cast h2
    simp only [Int.cast_natCast, ite_true, qLo_eq]
    field_simp
    linarith only [hr]
  · have hr : (b:ℚ)*scale*piHi*d ≤ (p:ℚ)*u*base := by exact_mod_cast h3
    simp only [Int.cast_natCast, Bool.false_eq_true, ite_false, add_zero, qHi_eq]
    field_simp
    linarith only [hr]
  · have hr : (p:ℚ)*scale*base < ((b:ℚ)+1)*m*piLo*d := by exact_mod_cast h4
    simp only [Int.cast_natCast, Bool.false_eq_true, ite_false, add_zero, qLo_eq]
    field_simp
    linarith only [hr]

end SampleNat
