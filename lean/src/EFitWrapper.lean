import EFitTab100
import EFitTab101
import EFitTab110
import EFitTab111
import EFitTab200
import EFitTab201
import EFitTab210
import EFitTab211
import EFitCombine
import EFitData

/-! Normalization of the Bernstein certificates and the two physical ranges. -/
noncomputable section
namespace AppendixE.Fit.Scalar
open Real Set Pair
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500

def e6 (t : ℝ) := 1+t+t^2/2+t^3/6+t^4/24+t^5/120+t^6/720
def w₀ (a v : ℝ) := if v ≤ 0 then 0.16*(1+2.9*(a-2.9))
  else 1.55*(1+2.9*(a-2.9+v))
def w₁ (a v : ℝ) := if v ≤ 0 then 0.135*e6 (3.2*(a-3.2))
  else 3.9*(1+3.2*(a-3.2+v))

theorem tabs0 (a v : ℝ) (ha : 2.9 ≤ a) (hb : a ≤ 3.2) (hv : |v| ≤ 0.78) :
    Tables (a+v) (a-v) (w₀ a v) (R2 0.85 2.9 a v) := by
  obtain ⟨hl,hh⟩ := abs_le.mp hv
  refine ⟨?_,?_,?_,?_⟩
  · by_cases h : v ≤ 0
    · have h₁ : (29/10)+(3/10)*((a-(29/10))/(3/10))=a := by ring
      have h₂ : (-39/50)+(39/50)*((v-(-39/50))/(39/50))=v := by ring
      have hp := table1000 ((a-(29/10))/(3/10)) ((v-(-39/50))/(39/50))
          (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      rw [w₀,ite_eq_left h]
      norm_num at hp ⊢
      exact hp
    · have h₁ : (29/10)+(3/10)*((a-(29/10))/(3/10))=a := by ring
      have h₂ : 0+(39/50)*((v-0)/(39/50))=v := by ring
      have hp := table1001 ((a-(29/10))/(3/10)) ((v-0)/(39/50))
          (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      rw [w₀,ite_eq_right h]
      norm_num at hp ⊢
      exact hp
  · by_cases h : v ≤ 0
    · have h₁ : (29/10)+(3/10)*((a-(29/10))/(3/10))=a := by ring
      have h₂ : (-39/50)+(39/50)*((v-(-39/50))/(39/50))=v := by ring
      have hp := table1010 ((a-(29/10))/(3/10)) ((v-(-39/50))/(39/50))
          (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      rw [w₀,ite_eq_left h]
      norm_num at hp ⊢
      exact hp
    · have h₁ : (29/10)+(3/10)*((a-(29/10))/(3/10))=a := by ring
      have h₂ : 0+(39/50)*((v-0)/(39/50))=v := by ring
      have hp := table1011 ((a-(29/10))/(3/10)) ((v-0)/(39/50))
          (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      rw [w₀,ite_eq_right h]
      norm_num at hp ⊢
      exact hp
  · by_cases h : v ≤ 0
    · have h₁ : (29/10)+1*((a-(29/10))/1)=a := by ring
      have h₂ : (-39/50)+(39/50)*((v-(-39/50))/(39/50))=v := by ring
      have hp := table2000 ((a-(29/10))/1) ((v-(-39/50))/(39/50))
          (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      norm_num at hp ⊢
      exact hp
    · have h₁ : (29/10)+1*((a-(29/10))/1)=a := by ring
      have h₂ : 0+(39/50)*((v-0)/(39/50))=v := by ring
      have hp := table2001 ((a-(29/10))/1) ((v-0)/(39/50))
          (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      norm_num at hp ⊢
      exact hp
  · by_cases h : v ≤ 0
    · have h₁ : (29/10)+1*((a-(29/10))/1)=a := by ring
      have h₂ : (-39/50)+(39/50)*((v-(-39/50))/(39/50))=v := by ring
      have hp := table2010 ((a-(29/10))/1) ((v-(-39/50))/(39/50))
          (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      norm_num at hp ⊢
      exact hp
    · have h₁ : (29/10)+1*((a-(29/10))/1)=a := by ring
      have h₂ : 0+(39/50)*((v-0)/(39/50))=v := by ring
      have hp := table2011 ((a-(29/10))/1) ((v-0)/(39/50))
          (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      norm_num at hp ⊢
      exact hp

theorem tabs1 (a v : ℝ) (ha : 3.2 ≤ a) (hb : a ≤ 4.13) (hv : |v| ≤ 1.055) :
    Tables (a+v) (a-v) (w₁ a v) (R2 0.33 3.2 a v) := by
  obtain ⟨hl,hh⟩ := abs_le.mp hv
  refine ⟨?_,?_,?_,?_⟩
  · by_cases h : v ≤ 0
    · have h₁ : (16/5)+(93/100)*((a-(16/5))/(93/100))=a := by ring
      have h₂ : (-211/200)+(211/200)*((v-(-211/200))/(211/200))=v := by ring
      have hp := table1100 ((a-(16/5))/(93/100)) ((v-(-211/200))/(211/200))
          (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      rw [w₁,ite_eq_left h]
      unfold e6
      norm_num at hp ⊢
      exact hp
    · have h₁ : (16/5)+(93/100)*((a-(16/5))/(93/100))=a := by ring
      have h₂ : 0+(211/200)*((v-0)/(211/200))=v := by ring
      have hp := table1101 ((a-(16/5))/(93/100)) ((v-0)/(211/200))
          (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      rw [w₁,ite_eq_right h]
      norm_num at hp ⊢
      exact hp
  · by_cases h : v ≤ 0
    · have h₁ : (16/5)+(93/100)*((a-(16/5))/(93/100))=a := by ring
      have h₂ : (-211/200)+(211/200)*((v-(-211/200))/(211/200))=v := by ring
      have hp := table1110 ((a-(16/5))/(93/100)) ((v-(-211/200))/(211/200))
          (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      rw [w₁,ite_eq_left h]
      unfold e6
      norm_num at hp ⊢
      exact hp
    · have h₁ : (16/5)+(93/100)*((a-(16/5))/(93/100))=a := by ring
      have h₂ : 0+(211/200)*((v-0)/(211/200))=v := by ring
      have hp := table1111 ((a-(16/5))/(93/100)) ((v-0)/(211/200))
          (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      rw [w₁,ite_eq_right h]
      norm_num at hp ⊢
      exact hp
  · by_cases h : v ≤ 0
    · have h₁ : (16/5)+1*((a-(16/5))/1)=a := by ring
      have h₂ : (-211/200)+(211/200)*((v-(-211/200))/(211/200))=v := by ring
      have hp := table2100 ((a-(16/5))/1) ((v-(-211/200))/(211/200))
          (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      norm_num at hp ⊢
      exact hp
    · have h₁ : (16/5)+1*((a-(16/5))/1)=a := by ring
      have h₂ : 0+(211/200)*((v-0)/(211/200))=v := by ring
      have hp := table2101 ((a-(16/5))/1) ((v-0)/(211/200))
          (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      norm_num at hp ⊢
      exact hp
  · by_cases h : v ≤ 0
    · by_cases g : v ≤ -0.55
      · have h₁ : (16/5)+1*((a-(16/5))/1)=a := by ring
        have h₂ : (-211/200)+(101/200)*((v-(-211/200))/(101/200))=v := by ring
        have hp := table2110 ((a-(16/5))/1) ((v-(-211/200))/(101/200))
            (by linarith) (by linarith) (by linarith)
        rw [h₁,h₂] at hp
        norm_num at hp ⊢
        exact hp
      · have h₁ : (16/5)+1*((a-(16/5))/1)=a := by ring
        have h₂ : (-11/20)+(11/20)*((v-(-11/20))/(11/20))=v := by ring
        have hp := table2111 ((a-(16/5))/1) ((v-(-11/20))/(11/20))
            (by linarith) (by linarith) (by linarith)
        rw [h₁,h₂] at hp
        norm_num at hp ⊢
        exact hp
    · have h₁ : (16/5)+1*((a-(16/5))/1)=a := by ring
      have h₂ : 0+(211/200)*((v-0)/(211/200))=v := by ring
      have hp := table2112 ((a-(16/5))/1) ((v-0)/(211/200))
          (by linarith) (by linarith) (by linarith)
      rw [h₁,h₂] at hp
      norm_num at hp ⊢
      exact hp

end AppendixE.Fit.Scalar
