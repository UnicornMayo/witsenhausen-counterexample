import EOddsFixed
import EEndStiffness

noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank End.Ref AppendixD.Force
set_option maxHeartbeats 2400000

def row (x y t : ℝ) := G x + y*t
def oriented (o x y t : ℝ) := o*T (row x y t)
theorem row_diff (x y t : ℝ) : HasDerivAt (row x y) y t := (affine (G x) y t).first

variable {o x y t : ℝ}

theorem orient_zero (o : ℝ) (hx : x ∈ Ioo (-50:ℝ) 50) (y : ℝ) :
    oriented o x y 0 = o*x := by
  rw [oriented,row,mul_zero,add_zero,T_eq (Ioo_subset_Icc_self hx)]

theorem orient_rate (ho : o=1 ∨ o= -1)
    (h : G (T (row x y t)) = row x y t) (ht : T (row x y t) ∈ Ioo (-50) 50) :
    HasDerivAt (oriented o x y) (o*y/γ (oriented o x y t)) t := by
  have hs := slope_eq (Ioo_subset_Icc_self ht)
  rw [h] at hs
  refine (((T_deriv _).comp t (row_diff x y t)).const_mul o).congr_deriv ?_
  rw [hs,oriented]
  rcases ho with rfl|rfl
  · rw [one_mul,one_mul];ring
  simp only [neg_one_mul,even_gamma];ring

theorem row_event (hx : x ∈ Ioo (-50:ℝ) 50) (y : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), G (T (row x y t)) = row x y t ∧
      T (row x y t) = End.quantile G (row x y t) ∧ T (row x y t) ∈ Ioo (-50) 50 := by
  have hu := (row_diff x y 0).continuousAt
  have ht : Tendsto (row x y) (𝓝 0) (𝓝 (G x)) := by
    simpa only [row,mul_zero,add_zero] using hu.tendsto
  exact ht.eventually (Tevent hx)

theorem Slot.along (b : Slot) (ho : o=1 ∨ o= -1) (hx : x ∈ Ioo (-50:ℝ) 50) (y : ℝ) :
    Two (fun t => b.cost (oriented o x y t)) 0 (o*y*b.grad (o*x))
      (b.curv (o*x)*y^2/γ x) := by
  have hr := row_event hx y
  have h₀ := orient_zero o hx y
  refine ⟨fun t => o*y*b.grad (oriented o x y t),?_,by simp only [h₀],?_⟩
  · filter_upwards [hr] with t ht
    refine ((b.d₁ _).comp t (orient_rate ho ht.1 ht.2.2)).congr_deriv ?_
    have := gamma_pos (oriented o x y t)
    field_simp
  have h := hr.self_of_nhds
  refine (((b.d₂ _).comp 0 (orient_rate ho h.1 h.2.2)).const_mul (o*y)).congr_deriv ?_
  rw [h₀]
  rcases ho with rfl|rfl
  · rw [one_mul];ring
  simp only [neg_one_mul,even_gamma];ring

variable (e : Edge) (f : Face) (c δ : Cuts)
def residual (t : ℝ) :=
  Price.branchPotential f e.z + Price.Vminus (-e.w) +
    (outer e.z (oriented 1 (c 0) (δ 0) t) +
     inner e.z (oriented 1 (c 1) (δ 1) t) +
     outer (-e.w) (oriented (-1) (c 2) (δ 2) t) +
     inner (-e.w) (oriented (-1) (c 1) (δ 1) t)) -
    f.rate*(row (c 1) (δ 1) t - G (e.w-3.18))

def B : Cuts :=
  ![outerC e.z (c 0)/γ (c 0),
    (innerC e.z (c 1)+innerC (-e.w) (-(c 1)))/γ (c 1),
    outerC (-e.w) (-(c 2))/γ (c 2)]
def fixedFirst : Cuts :=
  ![outerG e.z (c 0),innerG e.z (c 1)-innerG (-e.w) (-(c 1))-f.rate,
    -outerG (-e.w) (-(c 2))]

theorem mean_range (he : Physical e) : |e.z| ≤ 26 ∧ |-e.w| ≤ 26 := by
  have hm := he.1.within.mean
  have hd := he.1.within.gap
  unfold Edge.d at hd
  rw [abs_neg,abs_le,abs_le]
  exact ⟨⟨by linarith [hm.1],by linarith [hm.2]⟩,
    ⟨by linarith [hm.1,hd.1],by linarith [hm.2,hd.2]⟩⟩

theorem residual_two (he : Physical e) (hc : e.Box c) :
    Two (residual e f c δ) 0 (∑ i, fixedFirst e f c i*δ i) (∑ i, B e c i*δ i^2) := by
  have hx := wide he hc
  obtain ⟨hz,hw⟩ := mean_range e he
  have ha := (outSlot e.z).along (.inl rfl) (hx 0) (δ 0)
  have hb := (inSlot e.z (by linarith only [stiffness26 hz])).along (.inl rfl) (hx 1) (δ 1)
  have hc' := (outSlot (-e.w)).along (.inr rfl) (hx 2) (δ 2)
  have hd := (inSlot (-e.w) (by linarith only [stiffness26 hw])).along (.inr rfl) (hx 1) (δ 1)
  have const (x : ℝ) : Two (fun _ => x) 0 0 0 :=
    ⟨fun _ => 0,.of_forall fun _ => hasDerivAt_const _ _,rfl,hasDerivAt_const _ _⟩
  have ht := Two.scale f.rate ((affine (G (c 1)) (δ 1) 0).sub (const (G (e.w-3.18))))
  have hy := const (Price.branchPotential f e.z + Price.Vminus (-e.w))
  apply ((hy.add (((ha.add hb).add hc').add hd)).sub ht).adjust
  · simp [Fin.sum_univ_three,fixedFirst,outSlot,inSlot];ring
  simp [Fin.sum_univ_three,B,outSlot,inSlot];ring

#print axioms residual_two
end AppendixE.Odds.Arc
