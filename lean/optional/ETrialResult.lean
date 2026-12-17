import ETrialCheck

/-! Five explicit Gaussian integrals over the outer nominal
reference interval, for every mean from zero through seventeen. -/
noncomputable section
namespace AppendixE.Lane.Trial
open Sign End.Ref Set
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

theorem bound {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) {j : ℕ} (hj : j<5) :
    |Series.moments (8.5+8.5*x) (8.5+8.5*x) (R (8.5+8.5*x)) j -
     surface x 0 0 (target j)/2^90| ≤ 1/2^60 := by
  have ht := List.all_eq_true.mp check j (List.mem_range.mpr hj)
  have he := (calculated hx j).near (q:=target j) (r:=2^32) ht
  have hd : (F.D:ℝ) = 2^92 := by norm_num [F,Format.D]
  rw [hd,Int.cast_pow,Int.cast_ofNat] at he
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2]

theorem reference {z : ℝ} (hz : z ∈ Icc (0:ℝ) 17) {j : ℕ} (hj : j<5) :
    |(∫ u in z..z+R z, (u-z)^j*γ u)/γ z -
      surface ((z-8.5)/8.5) 0 0 (target j)/2^90| ≤ 1/2^60 := by
  have hx : (z-8.5)/8.5 ∈ Icc (-1:ℝ) 1 := ⟨by rw [le_div_iff₀ (by norm_num)];linarith [hz.1],by rw [div_le_iff₀ (by norm_num)];linarith [hz.2]⟩
  have h := bound hx hj
  rw [show 8.5+8.5*((z-8.5)/8.5)=z by ring] at h
  exact h

#print axioms reference
end AppendixE.Lane.Trial
