import EFitBox
import EFitMix

/-! Rational witnesses for two-width Gaussian trial envelopes. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 11000000
set_option maxRecDepth 19000

def D16 : Patch := ⟨B3,(19/50),(39/40),(3352903/500000),(357371/250000),(17/38),(14499/4000),(-64186971/3200000),(137/20),(1399/200),(17/32),(51/64),(3974559/1000000),(3861889/1000000),(4100623/1000000),(62334/15625)⟩
theorem test16 : D16.test := by decide +kernel

theorem rect16 {h s : ℝ} (hh : h ∈ Icc (137/20) (1399/200)) (hs : s ∈ Icc (17/32) (51/64))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D16 valid3 test16 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D16,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(2769/400))]

def D17 : Patch := ⟨B3,(19/50),(39/40),(3425403/500000),(731169/500000),(17/38),(15137/4000),(-67757219/3200000),(1399/200),(357/50),(17/32),(51/64),(4100623/1000000),(62334/15625),(1056899/250000),(4117751/1000000)⟩
theorem test17 : D17.test := by decide +kernel

theorem rect17 {h s : ℝ} (hh : h ∈ Icc (1399/200) (357/50)) (hs : s ∈ Icc (17/32) (51/64))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D17 valid3 test17 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D17,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(2827/400))]

def D18 : Patch := ⟨B3,(19/50),(39/40),(6512681/1000000),(627451/500000),(17/38),(7409/2000),(-16490711/800000),(137/20),(357/50),(51/64),(17/16),(3860777/1000000),(3749487/1000000),(4116679/1000000),(1002089/250000)⟩
theorem test18 : D18.test := by decide +kernel

theorem rect18 {h s : ℝ} (hh : h ∈ Icc (137/20) (357/50)) (hs : s ∈ Icc (51/64) (17/16))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D18 valid3 test18 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D18,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(1399/200))]

def D19 : Patch := ⟨B3,(19/50),(39/40),(3534153/500000),(298637/200000),(17/38),(8047/2000),(-18312839/800000),(357/50),(743/100),(17/32),(51/64),(2113279/500000),(4116679/1000000),(2241541/500000),(546993/125000)⟩
theorem test19 : D19.test := by decide +kernel

theorem rect19 {h s : ℝ} (hh : h ∈ Icc (357/50) (743/100)) (hs : s ∈ Icc (17/32) (51/64))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D19 valid3 test19 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D19,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(1457/200))]

def D20 : Patch := ⟨B3,(19/50),(39/40),(6802681/1000000),(627451/500000),(17/38),(8047/2000),(-18312839/800000),(357/50),(743/100),(51/64),(17/16),(4116679/1000000),(1002089/250000),(546993/125000),(4270487/1000000)⟩
theorem test20 : D20.test := by decide +kernel

theorem rect20 {h s : ℝ} (hh : h ∈ Icc (357/50) (743/100)) (hs : s ∈ Icc (51/64) (17/16))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D20 valid3 test20 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D20,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(1457/200))]
end AppendixE.Fit.GT
