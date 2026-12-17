import EEndMass

/-! The shared polynomial and the control and mass integrals used for E.7. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes AppendixD.Force

def nominal (a B U t : ℝ) :=
  a + 0.82*U^2 - 1.64*U*t^2 + B*(t^3-3*U*t) -
    (3*B*(t^2-U)-3.28*U*t)^2

def keep (q z : ℝ) := 0.04*∫ x in Ioi q, (x-z)^2 ∂source
def excess (s : ℝ) := ∫ x in Ioi s, x-s ∂source

theorem first_int (s : ℝ) : Integrable (fun x => x-s) source := by
  apply ((shift_int s).add (integrable_const (1:ℝ))).mono' (by fun_prop)
  refine .of_forall fun x => ?_
  simp only [Pi.add_apply,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x-s+1)],by nlinarith [sq_nonneg (x-s-1)]⟩

end AppendixE.End.Ref
end


/-!
Geometry and integrated prices for the three-group comparison in
Lemma E.7. The profiles are allowed to be arbitrary real functions.
The only global property of the reference intervals used here is
matching of consecutive endpoints and strict positivity of radii.
-/
noncomputable section
namespace WitsExt.Continuation
open MeasureTheory Real Set AppendixD.Bayes AppendixD.Switch
open AppendixE.End.Ref (nominal tail keep excess first_int γ_cont)

structure Field where
  R : ℝ → ℝ
  N : ℝ → ℝ
  pos : ∀ z, 0 < R z
  matching : ∀ z, N z - R (-N z) = z + R z
  A : ℝ → ℝ
  alpha : ℝ → ℝ
  beta : ℝ → ℝ
  target : ℝ

namespace Field
set_option maxHeartbeats 1200000
variable (f : Field)

def left (z : ℝ) := z - f.R (-z)
def right (z : ℝ) := z + f.R z
def group (z : ℝ) := source.restrict (Ioc (f.left z) (f.right z))
instance groupFinite (z : ℝ) : IsFiniteMeasure (f.group z) := by unfold group; infer_instance
def M (z : ℝ) := (f.group z).real univ

theorem ordered (z : ℝ) : f.left z < f.right z := by
  unfold left right
  linarith [f.pos z, f.pos (-z)]

theorem step (z : ℝ) : f.left (f.N z) = f.right z := f.matching z

theorem gap_pos (z : ℝ) : 0 < f.N z-z := by
  linarith [f.matching z, f.pos z, f.pos (-f.N z)]

theorem mass_eq (z : ℝ) : f.M z = source.real (Ioc (f.left z) (f.right z)) := by
  unfold M group
  rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]

theorem m_pos (z : ℝ) : 0 < f.M z := by
  have h : f.M z = ∫ x in f.left z..f.right z, γ x := by
    have h := source_set (s:=Ioc (f.left z) (f.right z)) measurableSet_Ioc (fun _ => 1)
    rw [f.mass_eq, intervalIntegral.integral_of_le (f.ordered z).le]
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  rw [h]
  apply intervalIntegral.integral_pos (f.ordered z) γ_cont.continuousOn
  · exact fun x _ => (γ_pos x).le
  exact ⟨f.left z,left_mem_Icc.mpr (f.ordered z).le,γ_pos _⟩

theorem mirror (z : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x ∂f.group (-z)) = ∫ x, g (-x) ∂f.group z := by
  unfold group
  rw [source_set measurableSet_Ioc,source_set measurableSet_Ioc,
    ←intervalIntegral.integral_of_le (f.ordered z).le,
    ←intervalIntegral.integral_of_le (f.ordered (-z)).le]
  have h := intervalIntegral.integral_comp_neg (a:=f.left z) (b:=f.right z) (fun x => γ x*g x)
  have he (x : ℝ) : γ (-x) = γ x := by unfold γ NormalTail.φ;rw [neg_div,neg_sq]
  simp only [he] at h
  rw [show -f.right z = f.left (-z) by unfold right left; rw [neg_neg];ring,
    show -f.left z = f.right (-z) by unfold left right;ring] at h
  exact h.symm

theorem even_mass (z : ℝ) : f.M (-z) = f.M z := by
  have h := f.mirror z (fun _ => 1)
  simpa only [M, integral_const, smul_eq_mul, mul_one] using h

theorem mass_next (z : ℝ) : f.M (f.N z)+tail (f.right (f.N z)) = tail (f.right z) := by
  have hd : Disjoint (Ioc (f.left (f.N z)) (f.right (f.N z))) (Ioi (f.right (f.N z))) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  rw [f.mass_eq,tail,tail,←measureReal_union hd measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi (f.ordered (f.N z)).le, f.step]

theorem int_group (z : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (f.group z) :=
  (hg.integrableOn_Icc (μ:=source) (a:=f.left z) (b:=f.right z)).mono_set Ioc_subset_Icc_self

def stiffness (z : ℝ) := 1.04 + f.alpha z + f.alpha (-z)
def b (z : ℝ) := (∫ x, x ∂f.group z) / f.M z
def k (z : ℝ) := 0.04 / f.stiffness z
def v (z x : ℝ) := f.k z * (x-f.b z)
def P (z : ℝ) := ∫ x, (f.v z x)^2 ∂f.group z
def u (z : ℝ) := f.P z / f.M z
def skew (z : ℝ) := ∫ x, (f.v z x)^3 ∂f.group z
def w (z x : ℝ) := nominal (f.A z) (f.beta z) (f.u z) (f.v z x)
def F (z x : ℝ) := 0.04*(x-z)^2 - f.stiffness z*(f.v z x)^2 + f.w z x + f.w (-z) (-x) - f.target
def H (z : ℝ) := ∫ x, f.F z x ∂f.group z
def ctrl (z : ℝ) := 0.04*∫ x, (x-z)^2 ∂f.group z

theorem v_cont (z : ℝ) : Continuous (f.v z) := by unfold v; fun_prop

theorem neg_b (z : ℝ) : f.b (-z) = -f.b z := by
  rw [b,b,f.mirror,integral_neg,f.even_mass,neg_div]

theorem neg_stiffness (z : ℝ) : f.stiffness (-z) = f.stiffness z := by
  unfold stiffness
  rw [neg_neg]; ring

theorem neg_v (z x : ℝ) : f.v (-z) (-x) = -f.v z x := by
  unfold v k
  rw [f.neg_stiffness,f.neg_b]; ring

theorem neg_u (z : ℝ) : f.u (-z) = f.u z := by
  unfold u P
  rw [f.mirror,f.even_mass]
  simp_rw [f.neg_v,neg_sq]

theorem neg_w (z x : ℝ) :
    f.w (-z) (-x) = nominal (f.A (-z)) (-f.beta (-z)) (f.u z) (f.v z x) := by
  unfold w
  rw [f.neg_u,f.neg_v]
  unfold nominal
  ring

theorem int_nom (z a B : ℝ) :
    Integrable (fun x => nominal a B (f.u z) (f.v z x)) (f.group z) := by
  apply f.int_group
  unfold nominal v
  fun_prop

theorem centered (z : ℝ) : (∫ x, f.v z x ∂f.group z) = 0 := by
  unfold v
  rw [integral_const_mul, integral_sub (f.int_group z continuous_id') (integrable_const _),
    integral_const, smul_eq_mul]
  change f.k z * ((∫ x, x ∂f.group z) - f.M z * f.b z) = 0
  rw [b, mul_div_cancel₀ _ (f.m_pos z).ne', sub_self, mul_zero]

/-- Integrating the cubic includes the centering term in the price. -/
theorem corrected_cubic (z B : ℝ) :
    (∫ x, B * ((f.v z x)^3 - 3 * f.u z * f.v z x) ∂f.group z) / f.M z =
       B * (f.skew z / f.M z) := by
  have h₃ : Integrable (fun x => (f.v z x)^3) (f.group z) :=
    f.int_group z ((f.v_cont z).pow 3)
  rw [integral_const_mul, integral_sub h₃
    ((f.int_group z (f.v_cont z)).const_mul _), integral_const_mul, f.centered,
    mul_zero, sub_zero, mul_div_assoc]
  rfl

/-- The quadratic term left by integrating a nominal price has
nonpositive sign. The dropped square costs are also nonnegative. -/
theorem nom_bound (z a B : ℝ) :
    (∫ x, nominal a B (f.u z) (f.v z x) ∂f.group z) ≤ f.M z*a + B*f.skew z := by
  have hv₂ : Integrable (fun x => (f.v z x)^2) (f.group z) :=
    f.int_group z ((f.v_cont z).pow 2)
  have hv₃ : Integrable (fun x => (f.v z x)^3) (f.group z) :=
    f.int_group z ((f.v_cont z).pow 3)
  let c := a+0.82*(f.u z)^2
  let r := 1.64*f.u z
  let t := 3*f.u z
  have h₁ : Integrable (fun x => c-r*(f.v z x)^2) (f.group z) :=
    (integrable_const c).sub (hv₂.const_mul _)
  have h₂ : Integrable (fun x => (f.v z x)^3-t*f.v z x) (f.group z) :=
    hv₃.sub ((f.int_group z (f.v_cont z)).const_mul _)
  apply le_trans (b:=(∫ x, c-r*(f.v z x)^2 + B*((f.v z x)^3-t*f.v z x) ∂f.group z))
  · exact integral_mono (f.int_nom z a B) (h₁.add (h₂.const_mul B))
      (fun _ => sub_le_self _ (sq_nonneg _))
  rw [integral_add h₁ (h₂.const_mul B),
    integral_sub (integrable_const _) (hv₂.const_mul _),integral_const,smul_eq_mul,
    integral_const_mul,integral_const_mul,
    integral_sub hv₃ ((f.int_group z (f.v_cont z)).const_mul _),integral_const_mul,f.centered]
  change f.M z*c-r*f.P z+B*(f.skew z-t*0) ≤ f.M z*a+B*f.skew z
  have hp : f.P z = f.M z*f.u z := by rw [u,mul_div_cancel₀ _ (f.m_pos _).ne']
  rw [hp]
  unfold c r
  linarith only [mul_nonneg (f.m_pos z).le (sq_nonneg (f.u z))]

#print axioms nom_bound
end Field
end WitsExt.Continuation
