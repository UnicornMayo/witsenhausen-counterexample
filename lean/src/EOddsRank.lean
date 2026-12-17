import EOddsCost

/-! Specialize the rank comparison to the Gaussian atomic overlap
and two genuine C² mass-coordinate primitives. The supplemental
diagonal B represents terms independent of the mass ratio. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixA AppendixD.Force Rank
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

variable {e : Edge} {c : Cuts}

def along (e : Edge) (c δ : Cuts) (F H : Primitive) :=
  Rank.along F H phi (shifted e.d) e.d (G (c 0)) (G (c 1)) (G (c 2)) (δ 0) (δ 1) (δ 2)

def rowZ (e : Edge) (c : Cuts) (F H : Primitive) :=
  (1-fbar F (G (c 0)) (G (c 1)) (logRatio c) (actualK e c)-
    fbar H (G (c 1)) (G (c 2)) (-logRatio c) (actualK e c))/2

def rowV (e : Edge) (c : Cuts) (F H : Primitive) : Values :=
  ![centered F (G (c 0)) (G (c 1)) (logRatio c) (actualK e c) (G (c 0)),
    centered F (G (c 0)) (G (c 1)) (logRatio c) (actualK e c) (G (c 1)),
    centered H (G (c 1)) (G (c 2)) (-logRatio c) (actualK e c) (G (c 1)),
    centered H (G (c 1)) (G (c 2)) (-logRatio c) (actualK e c) (G (c 2))]

def diagonal (c : Cuts) (F H : Primitive) : Cuts :=
  ![-F.X (G (c 0)) (logRatio c),
    F.X (G (c 1)) (logRatio c)-H.X (G (c 1)) (-logRatio c),
    H.X (G (c 2)) (-logRatio c)]

def margin (c B : Cuts) (F H : Primitive) : Cuts :=
  fun i => γ (c i)*(diagonal c F H i+B i)-Λ i

structure Data (e : Edge) (c B : Cuts) (F H : Primitive) : Prop where
  positive : ∀ i, 0 < margin c B F H i
  bounds : Coefficients e c (margin c B F H) (score (rowZ e c F H) (rowV e c F H))

theorem first_sum (c δ : Cuts) :
    (∑ i, base c i*δ i) = Rank.H (leftMass c) (rightMass c) (δ 0) (δ 1) (δ 2) := by
  rw [Fin.sum_univ_three,Rank.H]
  change -(1:ℝ)/leftMass c*δ 0 + (1/leftMass c+1/rightMass c)*δ 1 +
    -(1:ℝ)/rightMass c*δ 2 = _
  ring

theorem second_sum (c δ : Cuts) (hm : 0 < leftMass c) (hn : 0 < rightMass c)
    (z : ℝ) (v : Values) :
    (∑ i, correction c z v i*δ i) =
      Rank.T (leftMass c) (rightMass c) (δ 0) (δ 1) (δ 2) z (v 0) (v 1) (v 2) (v 3) := by
  rw [Fin.sum_univ_three,Rank.combine _ _ _ _ _ _ _ _ _ _ hm hn,Rank.H]
  change -(z-v 0)/leftMass c*δ 0 + ((z-v 1)/leftMass c+(z-v 2)/rightMass c)*δ 1 +
    -(z-v 3)/rightMass c*δ 2 = _
  ring

theorem fixed_sum (c δ : Cuts) (F H : Primitive) :
    (∑ i, diagonal c F H i*δ i^2) =
      fixed F (G (c 0)) (G (c 1)) (logRatio c) (δ 0) (δ 1) +
      fixed H (G (c 1)) (G (c 2)) (-logRatio c) (δ 1) (δ 2) := by
  rw [Fin.sum_univ_three]
  change -F.X (G (c 0)) (logRatio c)*δ 0^2 +
    (F.X (G (c 1)) (logRatio c)-H.X (G (c 1)) (-logRatio c))*δ 1^2 +
    H.X (G (c 2)) (-logRatio c)*δ 2^2 = _
  unfold fixed
  ring

theorem curvature_eq (he : Physical e) (hc : e.Box c) (δ : Cuts) (F H : Primitive) :
    HasDerivAt (deriv (along e c δ F H))
      ((∑ i, diagonal c F H i*δ i^2) -
        2*actualK e c*(∑ i, base c i*δ i)*
          (∑ i, correction c (rowZ e c F H) (rowV e c F H) i*δ i)) 0 := by
  have hm : 0 < leftMass c := sub_pos.mpr (stateLaw.strict hc.ordered.1)
  have hn : 0 < rightMass c := sub_pos.mpr (stateLaw.strict hc.ordered.2)
  rw [fixed_sum,first_sum,second_sum _ _ hm hn]
  exact Rank.rank_integral F H phi_law (shifted_law e.d)
    (by linarith [he.1.within.gap.1]) hm hn (δ 0) (δ 1) (δ 2)

theorem hessian (he : Physical e) (hc : e.Box c) {F H : Primitive} {B : Cuts}
    (hi : Data e c B F H) (δ : Cuts) :
    (∑ i, (Λ i+0.01*margin c B F H i)*δ i^2/γ (c i)) ≤
      deriv (deriv (along e c δ F H)) 0 + ∑ i, B i*δ i^2 := by
  have hh := reserve he hc hi.positive hi.bounds δ
  have hd : (∑ i, (Λ i+margin c B F H i)*δ i^2/γ (c i)) =
      (∑ i, diagonal c F H i*δ i^2) + ∑ i, B i*δ i^2 := by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : 0 < γ (c i) := gamma_pos _
    rw [margin,add_sub_cancel, mul_assoc, mul_div_cancel_left₀ _ hg.ne']
    ring
  rw [hd] at hh
  rw [(curvature_eq he hc δ F H).deriv]
  linarith only [hh]

#print axioms curvature_eq
#print axioms hessian
end AppendixE.Odds
