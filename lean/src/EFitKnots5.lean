import EFitBox
import EFitMix

/-! Rational witnesses for two-width Gaussian trial envelopes. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 11000000
set_option maxRecDepth 19000

def D26 : Patch := ⟨B2,(21/100),(39/40),(4831/800),(117647/125000),0,(100/27),(-6377/270),(7241/1000),(1003/125),(17/16),(17/8),(3517143/1000000),(3056753/1000000),(843823/200000),(94921/25000)⟩
theorem test26 : D26.test := by decide +kernel

theorem rect26 {h s : ℝ} (hh : h ∈ Icc (7241/1000) (1003/125)) (hs : s ∈ Icc (17/16) (17/8))
    (ht : h+0-s ∈ Icc 3.80 8.03) : Hit lateL 0.21 0 h s := by
  apply verify D26 valid2 test26 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D26,lateL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(3053/400))]

def D27 : Patch := ⟨B0,(21/100),(39/40),(889/200),(16749/40000),0,(100/27),(-6377/270),(7241/1000),(1003/125),(17/8),(17/4),(3056753/1000000),(2241247/1000000),(94921/25000),(3089207/1000000)⟩
theorem test27 : D27.test := by decide +kernel

theorem rect27 {h s : ℝ} (hh : h ∈ Icc (7241/1000) (1003/125)) (hs : s ∈ Icc (17/8) (17/4))
    (ht : h+0-s ∈ Icc 3.80 8.03) : Hit lateL 0.21 0 h s := by
  apply verify D27 valid0 test27 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D27,lateL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(3053/400))]
end AppendixE.Fit.GT
