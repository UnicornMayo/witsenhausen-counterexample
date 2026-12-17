import EOddsJets
import EOddsSplit

/-! Transport of the two log-ratio derivatives from the globally
defined primitive to the conditional state law on one actual group. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Rank End.Ref
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200

variable {F : Primitive} {a : Local} {o p q : ℝ}

structure Link (a : Local) (F : Primitive) (o p q : ℝ) : Prop where
  localData : a.Regular
  repr : Represents F a.z a.d o
  orientation : (o=1 ∧ p=a.p ∧ q=a.q) ∨ (o= -1 ∧ p= -a.q ∧ q= -a.p)
  low : p ∈ Icc (-50:ℝ) 50
  high : q ∈ Icc (-50:ℝ) 50

namespace Link
theorem mass (h : Link a F o p q) : G q-G p = a.m := by
  rcases h.orientation with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · rfl
  exact reflect_G a.p a.q

theorem endpoint (h : Link a F o p q) (x : ℝ) (hx : x ∈ Icc (-50:ℝ) 50) :
    F.X (G x) a.L = a.coeff.slope (a.t (o*x))*(k a.z*(o*(γ x)⁻¹)) := by
  have hr := Along.left F.s (G x) a.L
  simp_rw [h.repr.value] at hr
  have hu := ((W_deriv a.z a.d a.L _).comp _ (v_deriv a.z _)).comp (G x)
    ((T_deriv (G x)).const_mul o)
  have he := hr.unique hu
  rw [T_eq hx,slope_eq hx] at he
  rw [he,h.localData.slope];ring

theorem bridge (h : Link a F o p q) {g j : ℝ → ℝ}
    (hj : Continuous j) (hg : ∀ x, HasDerivAt g (j (o*T x)) x) :
    g (G q)-g (G p) = a.m*(∫ x, j x ∂a.law) := by
  have hc : Continuous (fun x => j (o*x)) := hj.comp (continuous_const.mul continuous_id')
  have ht : Continuous (fun x => j (o*T x)) := hc.comp T_cont
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
    (ht.intervalIntegrable (G p) (G q)),variable_integral h.low h.high _ hc,
    ←Local.mass_integral h.localData]
  rcases h.orientation with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · simp only [one_mul]
  simp only [neg_one_mul,reflect_interval,neg_neg]

theorem first_at (h : Link a F o p q) (x : ℝ) (l : ℝ) :
    F.L x l = jet₁ a.z a.d l (v a.z (o*T x)) := by
  have hh : HasDerivAt (fun y => F.S x y) (F.L x l) l := Along.right F.s x l
  simp_rw [h.repr.value] at hh
  exact hh.unique (active_two _ _ _ _).first

theorem both_at (h : Link a F o p q) (x : ℝ) :
    HasDerivAt (fun t => F.H t a.L+F.Z t a.L)
      (jet₂ a.z a.d a.L (v a.z (o*T x))) x := by
  obtain ⟨u,hu,hv⟩ := h.repr.regular x a.L
  have he : F.L x = fun l => deriv (fun z => W a.z a.d z (v a.z (o*T x))) l := by
    ext l
    rw [h.first_at,(active_two _ _ _ _).first.deriv]
  rw [he] at hu
  refine ((Along.left F.h _ _).add hv).congr_deriv ?_
  rw [hu.unique (active_two _ _ _ _).second,h.first_at];ring

theorem first_eq (h : Link a F o p q) :
    (-a.σ/a.K)*(F.H (G q) a.L-F.H (G p) a.L) = a.m*a.bar₁ := by
  rw [mul_sub,←h.localData.H₁]
  refine h.bridge (g:=fun t => (-a.σ/a.K)*F.H t a.L) a.h₁_cont ?_
  intro x
  refine ((Along.left F.h _ _).const_mul _).congr_deriv ?_
  rw [h.first_at,h.localData.jet₁]

theorem both_eq (h : Link a F o p q) :
    (-a.σ/a.K)*((F.Z (G q) a.L-F.Z (G p) a.L)+(F.H (G q) a.L-F.H (G p) a.L)) =
      a.m*a.bar₂ := by
  have hr := h.bridge (g:=fun t => (-a.σ/a.K)*(F.H t a.L+F.Z t a.L)) a.h₂_cont
    (fun x => ((h.both_at x).const_mul _).congr_deriv (h.localData.jet₂ _))
  rw [h.localData.H₂] at hr
  linarith only [hr]

theorem fbar_eq (h : Link a F o p q) :
    -a.σ*fbar F (G p) (G q) a.L a.κ = a.bar₂ := by
  have hr := h.both_eq
  have hm := h.localData.mass
  have hk := h.localData.overlap
  unfold Local.K at hr
  unfold fbar
  field_simp at hr ⊢
  linarith only [hr]

theorem centered_eq (h : Link a F o p q) (x : ℝ) (hx : x ∈ Icc (-50:ℝ) 50) :
    -a.σ*centered F (G p) (G q) a.L a.κ (G x) = a.H₁ (o*x)-a.bar₁ := by
  have hr := h.first_eq
  have hz := h.localData.jet₁ (o*x)
  have hm := h.localData.mass
  have hk := h.localData.overlap
  unfold Rank.centered
  rw [h.mass,h.first_at,T_eq hx]
  unfold Local.K at hr hz
  field_simp at hr hz ⊢
  linarith only [hr,hz]

#print axioms centered_eq
#print axioms fbar_eq
end Link
end AppendixE.Odds.Arc
