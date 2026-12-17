import EFitBox
import EFitMix

/-! Rational witnesses for two-width Gaussian trial envelopes. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 11000000
set_option maxRecDepth 19000

def D1 : Patch := ⟨B3,(19/50),(49/50),(6394243/1000000),(1882353/1000000),(17/38),(91/32),(-1910939/128000),6,(257/40),0,(17/32),(3499041/1000000),(406711/125000),(3845109/1000000),(1803957/500000)⟩
theorem test1 : D1.test := by decide +kernel

theorem rect1 {h s : ℝ} (hh : h ∈ Icc 6 (257/40)) (hs : s ∈ Icc 0 (17/32))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D1 valid3 test1 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D1,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(497/80))]

def D2 : Patch := ⟨B2,(19/50),(49/50),(1472389/250000),(640019/500000),(17/38),(4363/1600),(-7275179/512000),6,(497/80),(17/32),(51/64),(3256269/1000000),(3134853/1000000),(428999/125000),(662563/200000)⟩
theorem test2 : D2.test := by decide +kernel

theorem rect2 {h s : ℝ} (hh : h ∈ Icc 6 (497/80)) (hs : s ∈ Icc (17/32) (51/64))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D2 valid2 test2 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D2,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(977/160))]

def D3 : Patch := ⟨B2,(19/50),(49/50),(762757/125000),(333239/250000),(17/38),(4737/1600),(-8018691/512000),(497/80),(257/40),(17/32),(51/64),(428999/125000),(662563/200000),(225647/62500),(3493379/1000000)⟩
theorem test3 : D3.test := by decide +kernel

theorem rect3 {h s : ℝ} (hh : h ∈ Icc (497/80) (257/40)) (hs : s ∈ Icc (17/32) (51/64))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D3 valid2 test3 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D3,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(1011/160))]

def D4 : Patch := ⟨B2,(19/50),(49/50),(5690337/1000000),(230337/200000),(17/38),(4363/1600),(-7275179/512000),6,(497/80),(51/64),(119/128),(3134853/1000000),(1537239/500000),(662563/200000),(813403/250000)⟩
theorem test4 : D4.test := by decide +kernel

theorem rect4 {h s : ℝ} (hh : h ∈ Icc 6 (497/80)) (hs : s ∈ Icc (51/64) (119/128))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D4 valid2 test4 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D4,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(977/160))]

def D5 : Patch := ⟨B1,(19/50),(49/50),(222301/40000),(107563/100000),(17/38),(4363/1600),(-7275179/512000),6,(497/80),(119/128),(17/16),(1537239/500000),(3014343/1000000),(813403/250000),(3194687/1000000)⟩
theorem test5 : D5.test := by decide +kernel

theorem rect5 {h s : ℝ} (hh : h ∈ Icc 6 (497/80)) (hs : s ∈ Icc (119/128) (17/16))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D5 valid1 test5 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D5,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(977/160))]
end AppendixE.Fit.GT
