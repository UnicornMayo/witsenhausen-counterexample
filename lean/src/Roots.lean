import Coverage
import Single
namespace Forest
open Packed
set_option maxHeartbeats 5000000
theorem root113041 : decode (Domains 113041) = ⟨0,438,84,106,0,24,0,24⟩ := by decide +kernel
theorem root113228 : decode (Domains 113228) = ⟨0,438,84,106,0,24,25,37⟩ := by decide +kernel
theorem root113341 : decode (Domains 113341) = ⟨0,438,84,106,25,37,0,24⟩ := by decide +kernel
theorem root113543 : decode (Domains 113543) = ⟨0,444,72,106,25,37,25,37⟩ := by decide +kernel
theorem root167377 : decode (Domains 167377) = ⟨0,426,107,144,0,24,0,24⟩ := by decide +kernel
theorem root194611 : decode (Domains 194611) = ⟨0,426,107,144,0,24,25,37⟩ := by decide +kernel
theorem root223295 : decode (Domains 223295) = ⟨0,426,107,144,25,37,0,24⟩ := by decide +kernel
theorem root224333 : decode (Domains 224333) = ⟨0,426,107,144,25,37,25,37⟩ := by decide +kernel
theorem root225718 : decode (Domains 225718) = ⟨0,407,145,159,0,24,0,24⟩ := by decide +kernel
theorem root225733 : decode (Domains 225733) = ⟨0,407,145,159,0,24,25,37⟩ := by decide +kernel
theorem root225863 : decode (Domains 225863) = ⟨0,407,145,159,25,37,0,24⟩ := by decide +kernel
theorem root226015 : decode (Domains 226015) = ⟨0,407,145,159,25,37,25,37⟩ := by decide +kernel
theorem root_cases (H : SiteFacts) (hl : ∀ i < 113014, Cells Goal Domains i) : Narrow := by
  have cover := joined Coverage_ok hl
  apply implies_cells H
  intro i k n m ho hn hm hk hu hs
  rcases (show (k ≤ 106) ∨ (107 ≤ k ∧ k ≤ 144) ∨ (145 ≤ k) by omega) with ha|ha|ha <;>
    by_cases hn1 : n < 25 <;> by_cases hm1 : m < 25
  · have hc := cover 113041 (by decide)
    rw [Cells,root113041] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 113228 (by decide)
    rw [Cells,root113228] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 113341 (by decide)
    rw [Cells,root113341] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 113543 (by decide)
    rw [Cells,root113543] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 167377 (by decide)
    rw [Cells,root167377] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 194611 (by decide)
    rw [Cells,root194611] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 223295 (by decide)
    rw [Cells,root223295] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 224333 (by decide)
    rw [Cells,root224333] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 225718 (by decide)
    rw [Cells,root225718] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 225733 (by decide)
    rw [Cells,root225733] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 225863 (by decide)
    rw [Cells,root225863] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
  · have hc := cover 226015 (by decide)
    rw [Cells,root226015] at hc
    apply hc _ _ _ _ ho
    simp only [Has]
    omega
#print axioms root_cases
end Forest
