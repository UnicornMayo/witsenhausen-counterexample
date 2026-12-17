import EBitDown

/-! Positive integer division at fixed precision. The reciprocal is
rounded down once. Its exact integer remainder controls the extra
error, which vanishes when the divisor divides the scale. -/
namespace AppendixE.Lane

def Format.divDebit (F : Format) (a : Ball) (i : ℕ) : ℤ :=
  -((-(F.full a*(F.D % (i:ℤ)))) / ((i:ℤ)*F.D))

def Format.divNat (F : Format) (a : Ball) (i : ℕ) : Ball :=
  (F.scalar (F.D/(i:ℤ)) F.k a).widen (F.divDebit a i)

def Format.divOK (F : Format) (a : Ball) (i : ℕ) : Prop :=
  0 < i ∧ F.downOK F.k ∧ |F.D/(i:ℤ)| * F.size a < cap F.w

instance (F : Format) (a : Ball) (i : ℕ) : Decidable (F.divOK a i) := by
  unfold Format.divOK
  infer_instance

end AppendixE.Lane

noncomputable section
namespace AppendixE.Lane
set_option maxHeartbeats 2100000
variable {F : Format} {a : Ball} {s x y : ℝ} {i : ℕ}

theorem Format.Holds.real_bound (h : F.Holds x y a s) :
    |s| * (F.D:ℝ) ≤ (F.full a:ℝ) := by
  have hd : (0:ℝ) < F.D := by exact_mod_cast F.dpos
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_intCast,abs_of_pos hd]
    using h.bound

theorem Format.Holds.div_error (ha : F.Holds x y a s) (hi : 0 < i) :
    |s/(i:ℝ) - ((↑(F.D/(i:ℤ)):ℝ)/2^F.k)*s| * (F.D:ℝ) ≤ (F.divDebit a i:ℝ) := by
  have hi' : (0:ℤ) < i := by exact_mod_cast hi
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  have hf : (0:ℝ) < i := by exact_mod_cast hi
  have he : (0:ℝ) ≤ (↑(F.D%(i:ℤ)):ℝ) := by exact_mod_cast Int.emod_nonneg F.D hi'.ne'
  have hz : (↑(F.D%(i:ℤ)):ℝ)+(i:ℝ)*(↑(F.D/(i:ℤ)):ℝ)=F.D := by
    exact_mod_cast Int.emod_add_mul_ediv F.D (i:ℤ)
  have hh : (F.full a:ℝ)*(↑(F.D%(i:ℤ)):ℝ) ≤ (i:ℝ)*F.D*(F.divDebit a i:ℤ) := by
    exact_mod_cast ceil_le ((i:ℤ)*F.D) (F.full a*(F.D%(i:ℤ))) (mul_pos hi' F.dpos)
  have hD : (2:ℝ)^F.k = F.D := by simp [Format.D]
  rw [hD, show s/(i:ℝ) - (↑(F.D/(i:ℤ)):ℝ)/F.D*s =
       s*(↑(F.D%(i:ℤ)):ℝ)/((i:ℝ)*F.D) by
       rw [eq_sub_iff_add_eq.mpr hz]
       field_simp,
    abs_div,abs_mul,abs_of_nonneg he,abs_of_pos (mul_pos hf hd)]
  apply le_of_mul_le_mul_left _ (mul_pos hf hd)
  calc
    _ = |s| * F.D * (↑(F.D%(i:ℤ)):ℝ) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right ha.real_bound he).trans hh

theorem Format.Holds.divNat (ha : F.Holds x y a s) (h : F.divOK a i) :
    F.Holds x y (F.divNat a i) (s/(i:ℝ)) :=
  (ha.scalar _ h.2.1 h.2.2).widen (ha.div_error h.1)

#print axioms Format.Holds.divNat
end AppendixE.Lane
