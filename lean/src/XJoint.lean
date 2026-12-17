import XSite

/-! Joint concavity after subtracting a(x-z)² implies all three
separate statements of Appendix A. The hypograph result works even
if the infimum is unbounded below for some marks. -/
noncomputable section
namespace WitsExt.Site.Data
open Set
set_option maxHeartbeats 2000000
variable {d : Data} {x z p ξ y w q η u v : ℝ}

theorem Below.joint (hp : d.Below z ξ x p) (hq : d.Below w η y q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (ha : d.τ (u*z+v*w)=u*d.τ z+v*d.τ w)
    (hw : ∀ t ∈ Icc 0 d.T, u*d.W t ξ + v*d.W t η ≤ d.W t (u*ξ+v*η)) :
    d.Below (u*z+v*w) (u*ξ+v*η) (u*x+v*y)
      (u*(p-d.a*(x-z)^2)+v*(q-d.a*(y-w)^2)+d.a*(u*x+v*y-(u*z+v*w))^2) := by
  simp only [Below,add_sub_cancel_right]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hp.1 hu,mul_le_mul_of_nonneg_left hq.1 hv,
      congrArg (fun b => b*d.L) hs]
  intro t ht
  have he : |u*x+v*y-(u*z+v*w)+d.τ (u*z+v*w)| ≤
      u*|x-z+d.τ z|+v*|y-w+d.τ w| := by
    rw [ha,show u*x+v*y-(u*z+v*w)+(u*d.τ z+v*d.τ w)=u*(x-z+d.τ z)+v*(y-w+d.τ w) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
  have h1 := mul_le_mul_of_nonneg_left (hp.2 t ht) hu
  have h2 := mul_le_mul_of_nonneg_left (hq.2 t ht) hv
  unfold trial at h1 h2 ⊢
  linarith only [h1,h2,hw t ht,mul_le_mul_of_nonneg_left he (mul_nonneg d.positive.le ht.1)]

def Joint (d : Data) (I : Set ℝ) (P : ℝ → ℝ → ℝ → ℝ) :=
  ∀ z ξ x w η y : ℝ, ξ ∈ I → η ∈ I → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
    d.τ (u*z+v*w)=u*d.τ z+v*d.τ w →
    u*(P z ξ x-d.a*(x-z)^2)+v*(P w η y-d.a*(y-w)^2) ≤
      P (u*z+v*w) (u*ξ+v*η) (u*x+v*y)-d.a*(u*x+v*y-(u*z+v*w))^2

variable {I : Set ℝ} {P : ℝ → ℝ → ℝ → ℝ}

theorem price_joint (hi : Convex ℝ I) (hb : ∀ ξ ∈ I, d.FiniteAt ξ)
    (hw : ∀ t ∈ Icc 0 d.T, ConcaveOn ℝ I (d.W t)) : d.Joint I d.price := by
  intro z ξ x w η y hξ hη u v hu hv hs ha
  have hm : u*ξ+v*η ∈ I := hi hξ hη hu hv hs
  rw [le_sub_iff_add_le]
  exact (below_iff (hb _ hm)).mp
    ((self_below (hb _ hξ)).joint (self_below (hb _ hη)) hu hv hs ha
      fun t ht => (hw t ht).2 hξ hη hu hv hs)

theorem Joint.clip (h : d.Joint I P) (C : ℝ) :
    d.Joint I (fun z ξ x => min C (P z ξ x)) := by
  intro z ξ x w η y hξ hη u v hu hv hs ha
  dsimp only
  rw [le_sub_iff_add_le,le_min_iff]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (min_le_left C (P z ξ x)) hu
    have h₂ := mul_le_mul_of_nonneg_left (min_le_left C (P w η y)) hv
    have hl := mul_nonneg d.positive.le
      (mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-z-(y-w))))
    linarith only [h₁,h₂,hl,congrArg (fun b => b*C) hs,
      congrArg (fun b => b*(d.a*(u*(x-z)^2+v*(y-w)^2))) hs]
  · linarith only [h z ξ x w η y hξ hη u v hu hv hs ha,
      mul_le_mul_of_nonneg_left (min_le_right C (P z ξ x)) hu,
      mul_le_mul_of_nonneg_left (min_le_right C (P w η y)) hv]

theorem Joint.mark (h : d.Joint I P) (hi : Convex ℝ I) (z x : ℝ) :
    ConcaveOn ℝ I (fun ξ => P z ξ x) := by
  refine ⟨hi,?_⟩
  intro ξ hξ η hη u v hu hv hs
  simp only [smul_eq_mul]
  have c (b : ℝ) : u*b+v*b=b := by rw [← add_mul,hs,one_mul]
  have ht := h z ξ x z η x hξ hη u v hu hv hs (by rw [c,c])
  rw [c z,c x] at ht
  linarith only [ht,c (d.a*(x-z)^2)]

theorem Joint.state (h : d.Joint I P) (hξ : ξ ∈ I) (z : ℝ) :
    ConcaveOn ℝ univ (fun x => P z ξ x-d.a*x^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv hs
  simp only [smul_eq_mul]
  have c (b : ℝ) : u*b+v*b=b := by rw [← add_mul,hs,one_mul]
  have ht := h z ξ x z ξ y hξ hξ u v hu hv hs (by rw [c,c])
  rw [c z,c ξ] at ht
  linarith only [ht,c (d.a*z^2)]

theorem Joint.site (h : d.Joint I P) (hξ : ξ ∈ I) (x : ℝ)
    {S : Set ℝ} (hc : Convex ℝ S)
    (ha : ∀ z ∈ S, ∀ w ∈ S, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
      d.τ (u*z+v*w)=u*d.τ z+v*d.τ w) :
    ConcaveOn ℝ S (fun z => P z ξ x-d.a*z^2) := by
  refine ⟨hc,?_⟩
  intro z hz w hw u v hu hv hs
  simp only [smul_eq_mul]
  have c (b : ℝ) : u*b+v*b=b := by rw [← add_mul,hs,one_mul]
  have ht := h z ξ x w ξ x hξ hξ u v hu hv hs (ha z hz w hw u v hu hv hs)
  rw [c ξ,c x] at ht
  linarith only [ht,c (d.a*x^2)]

#print axioms Below.joint
#print axioms price_joint
#print axioms Joint.clip
#print axioms Joint.mark
#print axioms Joint.state
#print axioms Joint.site
end WitsExt.Site.Data
