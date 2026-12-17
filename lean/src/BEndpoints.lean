import BChecks

/-! Fixed rational trial data. Bounds for the two inverse square roots and
the nine exponential terms are proof witnesses. Every inequality is
checked from the displayed terms and ordinary rational arithmetic. -/
noncomputable section
namespace AppendixB.Trial
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def trial₀ : Test := ⟨1.5,0.5,1.5,0.5,0⟩
theorem good₀ : Good trial₀ := by norm_num [Good,trial₀]

theorem left₀ : form 1 0 trial₀ 0.1875 (1.5^2) ≤ 2.122*mass trial₀^2 := by
  unfold trial₀
  refine check (Q:=0.81649) (R:=0.81649) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper_equal (A:=0.70711) (B:=0.70711) ?_ ?_)
    (block_upper_equal (A:=0.70711) (B:=0.70711) ?_ ?_)
    (block_upper_equal (A:=0.70711) (B:=0.70711) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem right₀ : form 1 0 trial₀ 0.1875 (2^2) ≤ 2.122*mass trial₀^2 := by
  unfold trial₀
  refine check (Q:=0.81649) (R:=0.81649) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper_equal (A:=0.70711) (B:=0.70711) ?_ ?_)
    (block_upper_equal (A:=0.70711) (B:=0.70711) ?_ ?_)
    (block_upper_equal (A:=0.70711) (B:=0.70711) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]
#print axioms right₀

def trial₁ : Test := ⟨1.75,0.5,4,0.5,0.5⟩
theorem good₁ : Good trial₁ := by norm_num [Good,trial₁]

theorem left₁ : form 1 0 trial₁ 0.153 (2^2) ≤ 2.573*mass trial₁^2 := by
  unfold trial₁
  refine check (Q:=0.75592) (R:=0.5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper_equal (A:=0.69064) (B:=0.69064) ?_ ?_)
    (block_upper_equal (A:=0.45576) (B:=0.45576) ?_ ?_)
    (block_upper_equal (A:=0.36294) (B:=0.36294) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem right₁ : form 1 0 trial₁ 0.153 (3.75^2) ≤ 2.573*mass trial₁^2 := by
  unfold trial₁
  refine check (Q:=0.75592) (R:=0.5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper_equal (A:=0.86177) (B:=0.86177) ?_ ?_)
    (block_upper_equal (A:=0.4481) (B:=0.4481) ?_ ?_)
    (block_upper_equal (A:=0.32773) (B:=0.32773) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]
#print axioms right₁

def trial₂ : Test := ⟨2.35,0.5,6.2,0.5,0.7⟩
theorem good₂ : Good trial₂ := by norm_num [Good,trial₂]

theorem left₂ : form 1 0 trial₂ 0.146 (3.75^2) ≤ 2.835*mass trial₂^2 := by
  unfold trial₂
  refine check (Q:=0.65232) (R:=0.4016) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper_equal (A:=0.62227) (B:=0.62227) ?_ ?_)
    (block_upper_equal (A:=0.3419) (B:=0.3419) ?_ ?_)
    (block_upper_equal (A:=0.2572) (B:=0.2572) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem right₂ : form 1 0 trial₂ 0.146 (5.86^2) ≤ 2.835*mass trial₂^2 := by
  unfold trial₂
  refine check (Q:=0.65232) (R:=0.4016) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper_equal (A:=0.80641) (B:=0.80641) ?_ ?_)
    (block_upper_equal (A:=0.31244) (B:=0.31244) ?_ ?_)
    (block_upper_equal (A:=0.20985) (B:=0.20985) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]
#print axioms right₂

def trial₃ : Test := ⟨2.4,0.5435,6.8,0.5715,0.46⟩
theorem good₃ : Good trial₃ := by norm_num [Good,trial₃]

theorem left₃ : form (1/6) (1/6) trial₃ 0.111 (3.75^2) ≤ 3.095*mass trial₃^2 := by
  unfold trial₃
  refine check (Q:=0.64549) (R:=0.38348) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper (A:=0.68552) (B:=1.48473) (C:=2.32125) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.32482) (B:=0.89441) (C:=1.28368) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.23829) (B:=0.70542) (C:=0.96043) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem right₃ : form (1/6) (1/6) trial₃ 0.111 (5.2^2) ≤ 3.095*mass trial₃^2 := by
  unfold trial₃
  refine check (Q:=0.64549) (R:=0.38348) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper (A:=0.89581) (B:=3.9649) (C:=0.11245) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.30381) (B:=2.13232) (C:=0.04679) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.20417) (B:=1.64693) (C:=0.03162) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]
#print axioms right₃

def trial₄ : Test := ⟨3,0.539,9.4,0.5535,0.48⟩
theorem good₄ : Good trial₄ := by norm_num [Good,trial₄]

theorem left₄ : form (1/6) (1/6) trial₄ 0.1345 (5.2^2) ≤ 1.614*mass trial₄^2 := by
  unfold trial₄
  refine check (Q:=0.57735) (R:=0.32616) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper (A:=0.37022) (B:=1.31251) (C:=0.05103) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.15228) (B:=0.66253) (C:=0.02416) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.10757) (B:=0.49573) (C:=0.01726) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem right₄ : form (1/6) (1/6) trial₄ 0.1345 (5.7^2) ≤ 1.614*mass trial₄^2 := by
  unfold trial₄
  refine check (Q:=0.57735) (R:=0.32616) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper (A:=0.35639) (B:=1.63077) (C:=0.01253) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.13317) (B:=0.77929) (C:=0.00547) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.09174) (B:=0.57523) (C:=0.0038) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]
#print axioms right₄

def trial₅ : Test := ⟨3,0.539,9.4,0.5535,0.48⟩
theorem good₅ : Good trial₅ := by norm_num [Good,trial₅]

theorem left₅ : form (1/6) (1/6) trial₅ 0.141 (5.7^2) ≤ 1.32*mass trial₅^2 := by
  unfold trial₅
  refine check (Q:=0.57735) (R:=0.32616) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper (A:=0.28854) (B:=1.32014) (C:=0.01016) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.10783) (B:=0.6309) (C:=0.00444) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.07428) (B:=0.4657) (C:=0.00309) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem right₅ : form (1/6) (1/6) trial₅ 0.141 (6.4^2) ≤ 1.32*mass trial₅^2 := by
  unfold trial₅
  refine check (Q:=0.57735) (R:=0.32616) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_upper (A:=0.2574) (B:=1.75083) (C:=0.00113) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.08286) (B:=0.76841) (C:=0.00044) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (block_upper (A:=0.0549) (B:=0.55537) (C:=0.0003) (by norm_num) (by norm_num) ?_ ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]
#print axioms right₅
end AppendixB.Trial
