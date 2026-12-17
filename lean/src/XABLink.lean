import XSite
import BLocation

/-! The location test follows from the pointwise risk hypotheses without
requiring an independently proved lower bound for each incident site. -/
noncomputable section
namespace WitsExt.Site
open Set Gap
set_option maxHeartbeats 2000000
def invoice (d : ℝ → Data) (ξ : ℝ → ℝ) (z x : ℝ) := (d z).price z (ξ z) x

theorem location_of_risk {all I : Set ℝ} {Z : Finset ℝ} {a c C d₀ s x : ℝ}
    {e : ℝ → ℝ} (d : ℝ → Data) (ξ : ℝ → ℝ)
    (ha : 0 < a) (he : ∀ u, 0 ≤ e u) (hd : 0 < d₀) (hgap : C-c ≤ a*d₀^2)
    (hZ : Sites e a c C d₀ all Z)
    (hparam : ∀ z ∈ all, (d z).a = a)
    (hfinite : ∀ z ∈ all, (d z).FiniteAt (ξ z))
    (test : ∀ z ∈ all, |s-z| ≤ d₀ → |s-z| ≤ (d z).T ∧
      (d z).W |s-z| (ξ z) ≤ e s - (s-z)*(-2*a*(d z).τ z) + a*(s-z)^2)
    (hom : ∀ z ∈ all, z ∉ Z → ∀ v ∈ I, C ≤ invoice d ξ z v)
    (hx : x ∈ I) (hmin : H a e x = a*(s-x)^2 + e s)
    (hC : H a e x < C) (hi : ∀ z, Incident Z x z → H a e x < invoice d ξ z x) :
    Located e Z c d₀ x s := by
  refine Gap.location ha he hd hgap hZ ?_ hom hx hmin hC hi
  intro z hz hn
  apply Data.local_cost (e:=e) (hfinite z hz) (slope := -2*a*(d z).τ z) ?_ ?_ hn
  · intro _ hu
    rw [add_sub_cancel,hparam z hz]
    exact test z hz hu
  · rw [hparam z hz]
  · rw [hparam z hz,sub_sq_comm x s,hmin]
#print axioms location_of_risk
end WitsExt.Site
