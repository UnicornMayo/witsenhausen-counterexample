import EFitBox
import EFitMix

/-! Rational witnesses for two-width Gaussian trial envelopes. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 11000000
set_option maxRecDepth 19000

def D6 : Patch := ⟨B2,(19/50),(49/50),(5836431/1000000),(589813/500000),(17/38),(4737/1600),(-8018691/512000),(497/80),(257/40),(51/64),(17/16),(662563/200000),(3194687/1000000),(3493379/1000000),(844397/250000)⟩
theorem test6 : D6.test := by decide +kernel

theorem rect6 {h s : ℝ} (hh : h ∈ Icc (497/80) (257/40)) (hs : s ∈ Icc (51/64) (17/16))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D6 valid2 test6 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D6,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(1011/160))]

def D7 : Patch := ⟨B3,(19/50),(49/50),(6819243/1000000),(1882353/1000000),(17/38),(2649/800),(-2295411/128000),(257/40),(137/20),0,(17/32),(3845109/1000000),(1803957/500000),(2100541/500000),(3971839/1000000)⟩
theorem test7 : D7.test := by decide +kernel

theorem rect7 {h s : ℝ} (hh : h ∈ Icc (257/40) (137/20)) (hs : s ∈ Icc 0 (17/32))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D7 valid3 test7 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D7,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(531/80))]

def D8 : Patch := ⟨B2,(19/50),(49/50),(1578639/250000),(86551/62500),(17/38),(5111/1600),(-1757527/102400),(257/40),(531/80),(17/32),(51/64),(225647/62500),(3493379/1000000),(1895567/500000),(1838163/500000)⟩
theorem test8 : D8.test := by decide +kernel

theorem rect8 {h s : ℝ} (hh : h ∈ Icc (257/40) (531/80)) (hs : s ∈ Icc (17/32) (51/64))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D8 valid2 test8 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D8,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(209/32))]

def D9 : Patch := ⟨B3,(19/50),(49/50),(407941/62500),(692371/500000),(17/38),(1097/320),(-9582011/512000),(531/80),(137/20),(17/32),(51/64),(1895567/500000),(1838163/500000),(993537/250000),(3861463/1000000)⟩
theorem test9 : D9.test := by decide +kernel

theorem rect9 {h s : ℝ} (hh : h ∈ Icc (531/80) (137/20)) (hs : s ∈ Icc (17/32) (51/64))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D9 valid3 test9 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D9,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(1079/160))]

def D10 : Patch := ⟨B2,(19/50),(49/50),(6155181/1000000),(123301/100000),(17/38),(2649/800),(-2295411/128000),(257/40),(137/20),(51/64),(17/16),(3490853/1000000),(3374969/1000000),(154363/40000),(1873863/500000)⟩
theorem test10 : D10.test := by decide +kernel

theorem rect10 {h s : ℝ} (hh : h ∈ Icc (257/40) (137/20)) (hs : s ∈ Icc (51/64) (17/16))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D10 valid2 test10 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D10,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(531/80))]
end AppendixE.Fit.GT
