import CRegularize

noncomputable section
namespace GridTransfer
open Real Filter Topology MeasureTheory
set_option maxHeartbeats 1700000

theorem Relative.quadrature (p : Relative) {h : ℝ} (hh : 0 < h) (J : Finset ℤ) :
    h/(1+2*p.B/(exp (2*π*p.t/h)-1)) * ∑ j ∈ J, p.f ((j:ℝ)*h) ≤ ∫ x, p.f x := by
  let c := exp (2*π*p.t/h)-1
  have ht := p.ht
  have hc : 0 < c := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  let l := fun ε : ℝ => ∑ j ∈ J, p.f (h*(j:ℝ))*exp (-ε*(j:ℝ)^2)
  let r := fun ε : ℝ => (1+2*(p.B*exp (ε*(p.t/h)^2))/c)*(h⁻¹*(∫ x, p.f x))
  have hl : Continuous l := by unfold l; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hlim : l 0 ≤ r 0 := by
    refine le_of_tendsto_of_tendsto (hl.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
      (hr.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    have hm := (p.cut hh he).lattice J
    have ho := (p.cut hh he).nonneg
    rw [show 2*π*(p.cut hh he).R = 2*π*p.t/h from (mul_div_assoc _ _ _).symm] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (p.cut_le hh he)
      (show 0 ≤ 1+2*(p.cut hh he).B/c by positivity))
  simp only [l,r,neg_zero,zero_mul,exp_zero,mul_one] at hlim
  have hb := p.nonneg
  have hu : 0 < 1+2*p.B/c := by positivity
  simp_rw [show ∀ n : ℤ, (n:ℝ)*h = h*(n:ℝ) from fun n => mul_comm _ _]
  refine (mul_le_mul_of_nonneg_left hlim (div_pos hh hu).le).trans_eq ?_
  field_simp

lemma bounded_from_decay {f : ℝ → ℝ} (hf : Continuous f)
    (hd : Tendsto f (cocompact ℝ) (𝓝 0)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, f x ≤ A := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp (hd (gt_mem_nhds zero_lt_one))
  obtain ⟨b,hb⟩ := hK.bddAbove_image hf.continuousOn
  refine ⟨max b 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hb (Set.mem_image_of_mem f hx)).trans (le_max_left _ _)
  exact (show f x < 1 from h hx).le.trans (le_max_right _ _)

/-- The relative quadrature estimate preceding Proposition C.1.
Uniform decay of the strip is only used on its real axis. -/
theorem relative_quadrature {f : ℝ → ℝ} {F : ℂ → ℂ} {h t B : ℝ}
    (ht : 0 < t) (hh : 0 < h) (hf : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hre : ∀ x : ℝ, F x = (f x:ℂ)) (ha : ∀ z, |z.im| ≤ t → AnalyticAt ℂ F z)
    (hd : Tendsto f (cocompact ℝ) (𝓝 0))
    (hb : ∀ z : ℂ, |z.im| ≤ t → ‖F z‖ ≤ B*f z.re)
    (J : Finset ℤ) :
    h/(1+2*B/(exp (2*π*t/h)-1)) * ∑ j ∈ J, f ((j:ℝ)*h) ≤ ∫ x, f x := by
  by_cases hz : ∀ x, f x = 0
  · simp [show f = fun _ => 0 from funext hz]
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  have hB : 0 ≤ B := by
    have hh' := (norm_nonneg _).trans (hb x (by simpa using ht.le))
    exact nonneg_of_mul_nonneg_left hh' (lt_of_le_of_ne (hf x) (Ne.symm hx))
  have hc : Continuous f := by
    have h : Continuous (fun x : ℝ => F x) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (ha x (by simpa using ht.le)).continuousAt.comp Complex.continuous_ofReal.continuousAt
    simpa only [Function.comp_def,hre,Complex.ofReal_re] using Complex.continuous_re.comp h
  let p : Relative := ⟨B,hB,t,ht,f,F,hre,hf,fun z h => (ha z h).differentiableAt,hb,
    bounded_from_decay hc hd,hi⟩
  exact p.quadrature hh J
end GridTransfer
