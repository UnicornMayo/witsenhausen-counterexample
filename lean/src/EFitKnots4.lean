import EFitBox
import EFitMix

/-! Rational witnesses for two-width Gaussian trial envelopes. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 11000000
set_option maxRecDepth 19000

def D21 : Patch := ⟨B2,(19/50),(39/40),(2996809/500000),(117647/125000),(17/38),(483/125),(-4348131/200000),(137/20),(743/100),(17/16),(17/8),(3744883/1000000),(663327/200000),(1066553/250000),(483043/125000)⟩
theorem test21 : D21.test := by decide +kernel

theorem rect21 {h s : ℝ} (hh : h ∈ Icc (137/20) (743/100)) (hs : s ∈ Icc (17/16) (17/8))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D21 valid2 test21 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D21,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(357/50))]

def D22 : Patch := ⟨B0,(19/50),(39/40),(1099967/250000),(356417/1000000),(17/38),(483/125),(-4348131/200000),(137/20),(743/100),(17/8),(17/4),(663327/200000),(130559/50000),(483043/125000),(1614001/500000)⟩
theorem test22 : D22.test := by decide +kernel

theorem rect22 {h s : ℝ} (hh : h ∈ Icc (137/20) (743/100)) (hs : s ∈ Icc (17/8) (17/4))
    (ht : h+(17/38)-s ∈ Icc 3.80 8.03) : Hit earlyL 0.38 (17/38) h s := by
  apply verify D22 valid0 test22 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D22,earlyL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(357/50))]

def D23 : Patch := ⟨B4,(21/100),(39/40),(11787/1600),(1882353/1000000),0,(100/27),(-6377/270),(7241/1000),(1003/125),0,(17/32),(3995163/1000000),(938597/250000),(2333113/500000),(69377/15625)⟩
theorem test23 : D23.test := by decide +kernel

theorem rect23 {h s : ℝ} (hh : h ∈ Icc (7241/1000) (1003/125)) (hs : s ∈ Icc 0 (17/32))
    (ht : h+0-s ∈ Icc 3.80 8.03) : Hit lateL 0.21 0 h s := by
  apply verify D23 valid4 test23 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D23,lateL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(3053/400))]

def D24 : Patch := ⟨B3,(21/100),(39/40),(53119/8000),(1382511/1000000),0,(100/27),(-6377/270),(7241/1000),(3053/400),(17/32),(17/16),(938597/250000),(3517143/1000000),(2052057/500000),(3875851/1000000)⟩
theorem test24 : D24.test := by decide +kernel

theorem rect24 {h s : ℝ} (hh : h ∈ Icc (7241/1000) (3053/400)) (hs : s ∈ Icc (17/32) (17/16))
    (ht : h+0-s ∈ Icc 3.80 8.03) : Hit lateL 0.21 0 h s := by
  apply verify D24 valid3 test24 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D24,lateL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(29747/4000))]

def D25 : Patch := ⟨B3,(21/100),(39/40),(56251/8000),(1573061/1000000),0,(100/27),(-6377/270),(3053/400),(1003/125),(17/32),(17/16),(2052057/500000),(3875851/1000000),(69377/15625),(843823/200000)⟩
theorem test25 : D25.test := by decide +kernel

theorem rect25 {h s : ℝ} (hh : h ∈ Icc (3053/400) (1003/125)) (hs : s ∈ Icc (17/32) (17/16))
    (ht : h+0-s ∈ Icc 3.80 8.03) : Hit lateL 0.21 0 h s := by
  apply verify D25 valid3 test25 high_factor _ _ ht (by linarith only [hs.1])
  all_goals norm_num [D25,lateL,Set.mem_Icc]
  all_goals first | constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2] | linarith only [hh.1,hh.2,hs.1,hs.2,sq_nonneg (h-(31313/4000))]
end AppendixE.Fit.GT
