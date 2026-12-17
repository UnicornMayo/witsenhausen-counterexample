import EFitMeta

/-! Exact normalized expectations used in reference and incidence.
These identities hold for ordered and reversed strips. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real MeasureTheory Set End.Ref Heat
open AppendixD.Force (gamma_int)
set_option maxHeartbeats 3300000
set_option maxRecDepth 9200

theorem affine (a : Vec) (z p q : ℝ) :
    a.dot (Series.shift (window z p q) (data z).h (data z).k) =
    (∫ x in p..q, a.val (v z x)*γ x)/γ z := by
  rw [Vec.integral]
  simp_rw [show ∀ x, (data z).k*((x-z)-(data z).h)=v z x from point_eq z]

theorem cost_eq (z p q : ℝ) :
    (data z).cost (window z p q) = (∫ x in p..q, F z x*γ x)/γ z := by
  have he (x : ℝ) : F z x*γ x =
      (data z).base.val (v z x)*γ x + 0.04*((x-z)^2*γ x) - 0.16691*(x-z)^0*γ x := by
    rw [←F_eq];ring
  have := v_cont z
  have := gammaCont
  have h₁ : Continuous (fun x => (data z).base.val (v z x)*γ x) := by unfold Vec.val;fun_prop
  have h₂ : Continuous (fun x => 0.04*((x-z)^2*γ x)) := by fun_prop
  have h₃ : Continuous (fun x : ℝ => 0.16691*(x-z)^0*γ x) := by fun_prop
  have h₄ : Continuous (fun x => (data z).base.val (v z x)*γ x + 0.04*((x-z)^2*γ x)) := h₁.add h₂
  rw [Meta.cost,affine,window_eq,window_eq]
  simp_rw [he]
  rw [intervalIntegral.integral_sub (h₄.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  simp_rw [mul_assoc (0.16691:ℝ),intervalIntegral.integral_const_mul]
  ring

theorem reference_cost (z : ℝ) : (data z).cost (full z) = H z/γ z := by
  rw [full,cost_eq,H,group,gamma_int measurableSet_Ioc,intervalIntegral.integral_of_le (ordered z).le]

theorem flow_eq (z p q d L : ℝ) :
    ((data z).derivVec (truth d L) (Price.eta d)).dot
      (Series.shift (window z p q) (data z).h (data z).k) = flow z p q d L/γ z := by
  rw [affine,flow];simp_rw [jet_eq]

theorem D_eq (z p q : ℝ) :
    window z p q 1-(p-z)*window z p q 0=End.D γ q p/γ z := by
  have h := gammaCont
  have h₁ : Continuous (fun x => (x-z)*γ x) := by fun_prop
  have h₂ : Continuous (fun x => (p-z)*γ x) := by fun_prop
  have he (x : ℝ) : (x-p)*γ x = (x-z)*γ x - (p-z)*γ x := by ring
  rw [window_eq,window_eq,End.D]
  simp only [pow_one,pow_zero,one_mul,he]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

theorem mirror_D (x y : ℝ) : End.D γ (-x) (-y) = End.D γ x y := by
  have ht := Odds.Arc.reflect_interval (fun t => t- -y) y x
  simp only [show ∀ u : ℝ, -u- -y= -(u-y) by intro;ring,neg_mul,
    intervalIntegral.integral_neg] at ht
  rw [End.D,End.D,intervalIntegral.integral_symm,←ht,neg_neg]

def correction (z p q : ℝ) (m : Meta) (a : Heat.Input) (η : ℝ) :=
  let strip := window z (right z) q
  let extra := window z (left z) p
  let W := Series.shift (window z p q) m.h m.k
  m.cost strip - 0.085*(strip 1-R z*strip 0) +
    0.08*(extra 1+R (-z)*extra 0)+(m.δ a η).dot W

theorem correction_eq (z p q d L : ℝ) :
    correction z p q (data z) (truth d L) (Price.eta d) =
      Price.incident z p q d L/γ z := by
  have h₁ := D_eq z (right z) q
  have h₂ := D_eq z (left z) p
  rw [show right z-z=R z by unfold right;ring] at h₁
  rw [show left z-z= -R (-z) by unfold left;ring,neg_mul,sub_neg_eq_add] at h₂
  rw [Price.incident,Price.strip,show right (-z)= -left z by unfold right left;ring,mirror_D]
  simp only [correction,cost_eq,affine,difference_eq,h₁,h₂]
  ring

#print axioms reference_cost
#print axioms correction_eq
end AppendixE.Fit.Compare
