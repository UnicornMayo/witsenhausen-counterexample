import BChecks

/-! Six Gaussian trials on intervals of absolute spacings. Each use of
the Appendix B endpoint principle controls a full interval. The rational
witnesses for the two inverse square roots and the six exponential
quotients are verified by squaring and the cubic exponential estimate. -/
noncomputable section
namespace AppendixD.Binary
open Real MeasureTheory AppendixB AppendixB.Trial
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000

theorem weight9 : Weight (fun _ => 9/4) (4/9) 0 :=
  ⟨by norm_num,le_rfl,fun _ => by norm_num,measurable_const,fun _ => by norm_num⟩

theorem weight2 : Weight (fun _ => 2) (1/2) 0 :=
  ⟨by norm_num,le_rfl,fun _ => by norm_num,measurable_const,fun _ => by norm_num⟩

private theorem block_plain {a q u r v α x A B : ℝ} (ha : 0 ≤ a)
    (h₁ : entry q u r v 1 1 0 α x ≤ A) (h₂ : entry q u r v 1 0 0 α x ≤ B) :
    block a 0 q u r v α x ≤ A+a*B := by
  rw [block,zero_mul,add_zero]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha)

private def data₁ : Test := ⟨1.15,0.542,1.72,0.654,0.6⟩
private theorem good₁ : Good data₁ := by norm_num [Good,data₁]

private theorem left₁ : form (4/9) 0 data₁ 0.194 (1.5^2) ≤ 1.46*mass data₁^2 := by
  unfold data₁
  refine check (Q:=0.9325) (R:=0.76249) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.86057) (B:=1.01717) (by norm_num) ?_ ?_)
    (block_plain (A:=0.60934) (B:=0.88819) (by norm_num) ?_ ?_)
    (block_plain (A:=0.50027) (B:=0.81538) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

private theorem right₁ : form (4/9) 0 data₁ 0.194 (2.25^2) ≤ 1.46*mass data₁^2 := by
  unfold data₁
  refine check (Q:=0.9325) (R:=0.76249) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.84038) (B:=1.22419) (by norm_num) ?_ ?_)
    (block_plain (A:=0.48509) (B:=1.1325) (by norm_num) ?_ ?_)
    (block_plain (A:=0.36756) (B:=1.10324) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem range₁ {d : ℝ} (hl : 1.5 ≤ |d|) (hu : |d| ≤ 2.25) :
    |d|^2 * exp (-(0.194*|d|^2)) / 1.46 ≤ pair (fun _ => 9/4) d :=
  endpoint weight9 good₁ (by norm_num) (by norm_num) hl hu left₁ right₁

#print axioms range₁

private def data₂ : Test := ⟨1.73,0.537,4.08,0.567,0.76⟩
private theorem good₂ : Good data₂ := by norm_num [Good,data₂]

private theorem left₂ : form (4/9) 0 data₂ 0.153 (2.25^2) ≤ 1.76*mass data₂^2 := by
  unfold data₂
  refine check (Q:=0.76028) (R:=0.49507) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.63038) (B:=0.82038) (by norm_num) ?_ ?_)
    (block_plain (A:=0.38078) (B:=0.54311) (by norm_num) ?_ ?_)
    (block_plain (A:=0.29584) (B:=0.43545) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

private theorem right₂ : form (4/9) 0 data₂ 0.153 (3.0225^2) ≤ 1.76*mass data₂^2 := by
  unfold data₂
  refine check (Q:=0.76028) (R:=0.49507) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.62464) (B:=1.00485) (by norm_num) ?_ ?_)
    (block_plain (A:=0.3294) (B:=0.62517) (by norm_num) ?_ ?_)
    (block_plain (A:=0.24513) (B:=0.49243) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem range₂ {d : ℝ} (hl : 2.25 ≤ |d|) (hu : |d| ≤ 3.0225) :
    |d|^2 * exp (-(0.153*|d|^2)) / 1.76 ≤ pair (fun _ => 9/4) d :=
  endpoint weight9 good₂ (by norm_num) (by norm_num) hl hu left₂ right₂

#print axioms range₂

private def data₃ : Test := ⟨1.7,0.5275,4,0.5495,0.52⟩
private theorem good₃ : Good data₃ := by norm_num [Good,data₃]

private theorem left₃ : form (1/2) 0 data₃ 0.1534 (3.0225^2) ≤ 1.836*mass data₃^2 := by
  unfold data₃
  refine check (Q:=0.76696) (R:=0.5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.67407) (B:=0.96221) (by norm_num) ?_ ?_)
    (block_plain (A:=0.3604) (B:=0.57995) (by norm_num) ?_ ?_)
    (block_plain (A:=0.26851) (B:=0.4502) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

private theorem right₃ : form (1/2) 0 data₃ 0.1534 (3.45^2) ≤ 1.836*mass data₃^2 := by
  unfold data₃
  refine check (Q:=0.76696) (R:=0.5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.68297) (B:=1.08588) (by norm_num) ?_ ?_)
    (block_plain (A:=0.33445) (B:=0.62159) (by norm_num) ?_ ?_)
    (block_plain (A:=0.2421) (B:=0.47469) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem range₃ {d : ℝ} (hl : 3.0225 ≤ |d|) (hu : |d| ≤ 3.45) :
    |d|^2 * exp (-(0.1534*|d|^2)) / 1.836 ≤ pair (fun _ => 2) d :=
  endpoint weight2 good₃ (by norm_num) (by norm_num) hl hu left₃ right₃

#print axioms range₃

private def data₄ : Test := ⟨1.85,0.524,4.6,0.542,0.47⟩
private theorem good₄ : Good data₄ := by norm_num [Good,data₄]

private theorem left₄ : form (1/2) 0 data₄ 0.1495 (3.45^2) ≤ 1.921*mass data₄^2 := by
  unfold data₄
  refine check (Q:=0.73521) (R:=0.46625) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.65167) (B:=0.96391) (by norm_num) ?_ ?_)
    (block_plain (A:=0.32666) (B:=0.54884) (by norm_num) ?_ ?_)
    (block_plain (A:=0.2391) (B:=0.41895) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

private theorem right₄ : form (1/2) 0 data₄ 0.1495 (3.8^2) ≤ 1.921*mass data₄^2 := by
  unfold data₄
  refine check (Q:=0.73521) (R:=0.46625) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.66124) (B:=1.0632) (by norm_num) ?_ ?_)
    (block_plain (A:=0.30831) (B:=0.57862) (by norm_num) ?_ ?_)
    (block_plain (A:=0.22055) (B:=0.43552) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem range₄ {d : ℝ} (hl : 3.45 ≤ |d|) (hu : |d| ≤ 3.8) :
    |d|^2 * exp (-(0.1495*|d|^2)) / 1.921 ≤ pair (fun _ => 2) d :=
  endpoint weight2 good₄ (by norm_num) (by norm_num) hl hu left₄ right₄

#print axioms range₄

private def data₅ : Test := ⟨2.23,0.522,6.1,0.534,0.61⟩
private theorem good₅ : Good data₅ := by norm_num [Good,data₅]

private theorem left₅ : form (1/2) 0 data₅ 0.1455 (3.8^2) ≤ 2.037*mass data₅^2 := by
  unfold data₅
  refine check (Q:=0.66964) (R:=0.40488) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.55145) (B:=0.83051) (by norm_num) ?_ ?_)
    (block_plain (A:=0.27465) (B:=0.45518) (by norm_num) ?_ ?_)
    (block_plain (A:=0.20168) (B:=0.34428) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

private theorem right₅ : form (1/2) 0 data₅ 0.1455 (4.61^2) ≤ 2.037*mass data₅^2 := by
  unfold data₅
  refine check (Q:=0.66964) (R:=0.40488) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.5581) (B:=1.01965) (by norm_num) ?_ ?_)
    (block_plain (A:=0.23882) (B:=0.50233) (by norm_num) ?_ ?_)
    (block_plain (A:=0.16754) (B:=0.36806) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem range₅ {d : ℝ} (hl : 3.8 ≤ |d|) (hu : |d| ≤ 4.61) :
    |d|^2 * exp (-(0.1455*|d|^2)) / 2.037 ≤ pair (fun _ => 2) d :=
  endpoint weight2 good₅ (by norm_num) (by norm_num) hl hu left₅ right₅

#print axioms range₅

private def data₆ : Test := ⟨2.5,0.5195,7.3,0.528,0.56⟩
private theorem good₆ : Good data₆ := by norm_num [Good,data₆]

private theorem left₆ : form (1/2) 0 data₆ 0.1425 (4.61^2) ≤ 2.15*mass data₆^2 := by
  unfold data₆
  refine check (Q:=0.63245) (R:=0.37011) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.5195) (B:=0.8721) (by norm_num) ?_ ?_)
    (block_plain (A:=0.23303) (B:=0.42945) (by norm_num) ?_ ?_)
    (block_plain (A:=0.16662) (B:=0.31561) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

private theorem right₆ : form (1/2) 0 data₆ 0.1425 (5.0375^2) ≤ 2.15*mass data₆^2 := by
  unfold data₆
  refine check (Q:=0.63245) (R:=0.37011) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (rt_le (by norm_num) (by norm_num))
    (rt_le (by norm_num) (by norm_num))
    (block_plain (A:=0.52338) (B:=0.97152) (by norm_num) ?_ ?_)
    (block_plain (A:=0.21691) (B:=0.45011) (by norm_num) ?_ ?_)
    (block_plain (A:=0.15159) (B:=0.32504) (by norm_num) ?_ ?_)
    (by norm_num)
  all_goals
    unfold entry
    apply quot_le <;> norm_num [P,rate]

theorem range₆ {d : ℝ} (hl : 4.61 ≤ |d|) (hu : |d| ≤ 5.0375) :
    |d|^2 * exp (-(0.1425*|d|^2)) / 2.15 ≤ pair (fun _ => 2) d :=
  endpoint weight2 good₆ (by norm_num) (by norm_num) hl hu left₆ right₆

#print axioms range₆
end AppendixD.Binary
