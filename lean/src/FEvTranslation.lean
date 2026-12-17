import FEvKernel

/-! Appendix F.2. Joint deterministic enclosure with the center error
and the translation error both displayed. The paper uses fifteen even
correction terms at each center and translation indices zero to 76. -/
noncomputable section
namespace AppendixF.Even
open Real AppendixE.Series AppendixE.Series.Thermal
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

variable {D d L ℓ a b A₀ B₀ : ℝ} {k N n : ℕ}

theorem translated_enclosure (hD : 0 < D) (hd : 0 < d)
    (ha : a=(ℓ-L)/D) (hb : b=d^2/D^2-1) (hn : 0 < n)
    (hs : Small a b A₀ B₀ N k) :
    |D^(k+1)*Gk d L k -
      ∑ j ∈ Finset.range (N+1), P a b j * proposed D ℓ (k+j) n| ≤
      √(π/2)*Thermal.tail a b A₀ B₀ N k +
      ∑ j ∈ Finset.range (N+1), |P a b j| * radius D (k+j) (2*n) := by
  rw [Gk_eq hd]
  have ht := hs.integrate hD hd ha (show b=(d/D)^2-1 by rw [div_pow,hb])
  refine (abs_sub_le _ _ _).trans (add_le_add ht ?_)
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [add_comm j k,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (center_bound hD ℓ (k+j) n hn) (abs_nonneg _)

theorem translation_15_76 (hD : 0 < D) (hd : 0 < d)
    (ha : a=(ℓ-L)/D) (hb : b=d^2/D^2-1)
    (hs : U |a| 76 k + W |b| 76 k < 1) :
    |D^(k+1)*Gk d L k -
      ∑ j ∈ Finset.range 77, P a b j * proposed D ℓ (k+j) 15| ≤
      √(π/2)*Thermal.tail a b |a| |b| 76 k +
      ∑ j ∈ Finset.range 77, |P a b j| * radius D (k+j) 30 :=
  translated_enclosure hD hd ha hb (n:=15) (by decide) (N:=76) ⟨le_rfl,le_rfl,hs,by decide⟩

#print axioms translated_enclosure
#print axioms translation_15_76
end AppendixF.Even
