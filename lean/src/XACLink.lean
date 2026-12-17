import XJoint
import CInterpolation

/-! A common draw may correlate the mark, site and state. If the shift
is affine across the possible sites, only the variance of X−Z is needed. -/
noncomputable section
namespace WitsExt.Site
open AppendixC.Source GridTransfer Set
set_option maxHeartbeats 2600000

theorem joint_rounding {Ω : Type*} [Fintype Ω] {d : Data} {P : ℝ → ℝ → ℝ → ℝ}
    {S I : Set ℝ} (h : d.Joint I P) (hs : Convex ℝ S) (hi : Convex ℝ I)
    (ha : ∀ z ∈ S, ∀ w ∈ S, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
          d.τ (u*z+v*w)=u*d.τ z+v*d.τ w)
    (p : Law Ω) (Z M X : Ω → ℝ) (hz : ∀ i, Z i ∈ S) (hm : ∀ i, M i ∈ I) :
    p.avg (fun i => P (Z i) (M i) (X i)) ≤ P (p.avg Z) (p.avg M) (p.avg X) +
      d.a*(p.avg (fun i => (X i-Z i)^2) - (p.avg X - p.avg Z)^2) := by
  let f := fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2 - d.a*(q.2.2-q.1)^2
  have hc : ConcaveOn ℝ (S ×ˢ (I ×ˢ (univ : Set ℝ))) f := by
    refine ⟨hs.prod (hi.prod convex_univ),?_⟩
    intro b hb c hc u v hu hv he
    exact h b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 hb.2.1 hc.2.1 u v hu hv he
      (ha _ hb.1 _ hc.1 u v hu hv he)
  have hj := hc.le_map_sum (t:=Finset.univ) (w:=p.w)
    (p:=fun i => (Z i,M i,X i)) (fun i _ => p.nonneg i) p.total
    (fun i _ => ⟨hz i,hm i,mem_univ _⟩)
  simp only [f,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, mul_left_comm (p.w _) d.a,←Finset.mul_sum] at hj
  unfold Law.avg
  linarith only [hj]

theorem draw_bound {Ω : Type*} [Fintype Ω] {d : Data} {P : ℝ → ℝ → ℝ → ℝ}
    {S I : Set ℝ} (h : d.Joint I P) (hs : Convex ℝ S) (hi : Convex ℝ I)
    (ha : ∀ z ∈ S, ∀ w ∈ S, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
          d.τ (u*z+v*w)=u*d.τ z+v*d.τ w)
    (p : Law Ω) (Z M X : Ω → ℝ) (hz : ∀ i, Z i ∈ S) (hm : ∀ i, M i ∈ I)
    {η : ℝ} (hd : Draw p η (p.avg X-p.avg Z) (fun i => X i-Z i)) :
    p.avg (fun i => P (Z i) (M i) (X i)) ≤ P (p.avg Z) (p.avg M) (p.avg X) + d.a*η^2/4 := by
  linarith only [joint_rounding h hs hi ha p Z M X hz hm,
    mul_le_mul_of_nonneg_left hd.second d.positive.le]

#print axioms joint_rounding
#print axioms draw_bound
end WitsExt.Site
