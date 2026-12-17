import EFitBox
import EFitMix

/-! Rational witnesses for two-width Gaussian trial envelopes. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 11000000
set_option maxRecDepth 19000

def D11 : Patch := ⟨B1,(19/50),(49/50),(2533059/500000),(219771/250000),(17/38),(91/32),(-1910939/128000),6,(257/40),(17/16),(17/8),(752889/250000),(2540613/1000000),(3374969/1000000),(1463151/500000)⟩
theorem test11 : D11.test := by decide +kernel

theorem rect11 {h s : ℝ} (hh : h ∈ Icc 6 (257/40)) (hs : s ∈ Icc (17/16) (17/8))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D11 valid1 test11 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D11,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(497/80))]

def D12 : Patch := ⟨B1,(19/50),(49/50),(2745559/500000),(117647/125000),(17/38),(2649/800),(-2295411/128000),(257/40),(137/20),(17/16),(17/8),(3374969/1000000),(1463151/500000),(1873863/500000),(414993/125000)⟩
theorem test12 : D12.test := by decide +kernel

theorem rect12 {h s : ℝ} (hh : h ∈ Icc (257/40) (137/20)) (hs : s ∈ Icc (17/16) (17/8))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D12 valid1 test12 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D12,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(531/80))]

def D13 : Patch := ⟨B0,(19/50),(49/50),(2108059/500000),(407203/1000000),(17/38),(1231/400),(-524999/32000),6,(137/20),(17/8),(51/16),(2527361/1000000),(1040717/500000),(206777/62500),(364879/125000)⟩
theorem test13 : D13.test := by decide +kernel

theorem rect13 {h s : ℝ} (hh : h ∈ Icc 6 (137/20)) (hs : s ∈ Icc (17/8) (51/16))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D13 valid0 test13 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D13,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(257/40))]

def D14 : Patch := ⟨B0,(19/50),(49/50),(1683059/500000),(117647/500000),(17/38),(2649/800),(-2295411/128000),(257/40),(137/20),(51/16),(17/4),(62821/25000),(2163191/1000000),(586561/200000),(2616107/1000000)⟩
theorem test14 : D14.test := by decide +kernel

theorem rect14 {h s : ℝ} (hh : h ∈ Icc (257/40) (137/20)) (hs : s ∈ Icc (51/16) (17/4))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D14 valid0 test14 low_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D14,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(531/80))]

def D15 : Patch := ⟨B4,(19/50),(39/40),(7321743/1000000),(1882353/1000000),(17/38),(483/125),(-4348131/200000),(137/20),(743/100),0,(17/32),(419859/100000),(3969183/1000000),(2349019/500000),(447907/100000)⟩
theorem test15 : D15.test := by decide +kernel

theorem rect15 {h s : ℝ} (hh : h ∈ Icc (137/20) (743/100)) (hs : s ∈ Icc 0 (17/32))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D15 valid4 test15 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D15,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(357/50))]
end AppendixE.Fit.GT
