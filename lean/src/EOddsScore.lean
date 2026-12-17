import EOddsTransport
import EOddsOrient
import EOddsNorm

/-! Explicit identification of the fixed diagonal and all four
normalized rank-correction scores with the interval image. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real Set Rank End.Ref AppendixD.Force
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800

theorem Local.disp (a b : Local) (σ x : ℝ) :
    a.coeff.disp b.coeff σ (a.t x) =
      0.225*σ + 0.8*(σ + a.H₁ x - a.bar₁ + 0.5*a.bar₂ + 0.5*b.bar₂) := by
  unfold Intv.Terms.disp Intv.Terms.own Intv.Terms.other H₁ bar₁ bar₂
  rw [a.coeff.mean_linear,a.coeff_v]
  change 0.225*σ + 0.8*(σ + (a.coeff.pointH a.e a.g (a.t x) -
      (a.coeff.mean a.e a.g-0.5*a.coeff.mean a.f a.h) + a.coeff.V +
      a.rate*(a.ω^4*a.moment 4-(v a.z x)^4)) +
      (0.5*b.coeff.mean b.f b.h+b.coeff.V)) = _
  ring

theorem disp_score {a b : Local} {u w t σ x : ℝ}
    (ha : -σ*u=a.bar₂) (hb : -σ*w=b.bar₂) (ht : -σ*t=a.H₁ x-a.bar₁) :
    σ*(5/8+4/5*((1-u-w)/2-t)) = a.coeff.disp b.coeff σ (a.t x) := by
  rw [Local.disp]
  linarith only [ha,hb,ht]

theorem outer_id {a : Local} (h : a.Regular) :
    a.coeff.outerD = outerC a.z a.p - k a.z*a.coeff.slope (a.t a.p) - 0.015 := by
  unfold Intv.Terms.outerD outerC
  change 0.065-0.036*(k a.z/0.036)*(a.coeff.slope (a.t a.p)-
    a.coeff.reference (a.t a.p) (beta a.z))=_
  rw [h.reference]
  ring

theorem inner_id {a : Local} (h : a.Regular) :
    a.coeff.middleD = innerC a.z a.q + k a.z*a.coeff.slope (a.t a.q) -
      (0.08*(a.q-a.z)-0.08*v a.z a.q-0.085) := by
  unfold Intv.Terms.middleD innerC
  change 0.036*(k a.z/0.036)*(a.coeff.slope (a.t a.q)+
    a.coeff.reference (a.t a.q) (-beta (-a.z)))=_
  rw [h.reference]
  ring

variable {e : Edge} {c : Cuts} {F H : Primitive} {d₀ : ℝ}
abbrev Left (e : Edge) (c : Cuts) (F : Primitive) (d₀ : ℝ) :=
  Link (leftSide e c d₀) F 1 (c 0) (c 1)
abbrev Right (e : Edge) (c : Cuts) (H : Primitive) (d₀ : ℝ) :=
  Link (rightSide e c d₀) H (-1) (c 1) (c 2)

theorem links (he : Physical e) (hc : e.Box c)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1)) (hp : 0 < d₀) :
    Left e c F d₀ ∧ Right e c H d₀ := by
  obtain ⟨ha,hb⟩ := sides_regular he hc hp
  have hx (i) := Ioo_subset_Icc_self (wide he hc i)
  exact ⟨⟨ha,hf,.inl ⟨rfl,rfl,rfl⟩,hx 0,hx 1⟩,
    ⟨hb,hh,.inr ⟨rfl,by simp [rightSide],by simp [rightSide]⟩,hx 1,hx 2⟩⟩

theorem margins (hL : Left e c F d₀) (hR : Right e c H d₀) :
    let a := leftSide e c d₀
    let b := rightSide e c d₀
    let D := margin c (B e c) F H
    a.coeff.outerD = D 0 ∧ b.coeff.outerD = D 2 ∧
    0.08*e.d-0.21-0.08*(v e.z (c 1)+v (-e.w) (-(c 1))) +
      a.coeff.middleD + b.coeff.middleD = D 1 := by
  dsimp only
  rw [outer_id hL.localData,outer_id hR.localData,inner_id hL.localData,inner_id hR.localData]
  have h₀ := hL.endpoint _ hL.low
  have h₁ := hL.endpoint _ hL.high
  have h₂ := hR.endpoint _ hR.low
  have h₃ := hR.endpoint _ hR.high
  simp only [one_mul,neg_one_mul,leftSide,rightSide] at h₀ h₁ h₂ h₃ ⊢
  have hp := gamma_pos (c 0)
  have hq := gamma_pos (c 1)
  have hr := gamma_pos (c 2)
  simp [margin,diagonal,B,Λ,h₀,h₁,h₂,h₃,Edge.d]
  constructor
  · field_simp;ring
  constructor <;> field_simp <;> ring

theorem rank_input (hL : Left e c F d₀) (hR : Right e c H d₀) {w : ℤ}
    (hl : Intv.val w ≤ 0.08*e.d-0.21-0.08*(v e.z (c 1)+v (-e.w) (-(c 1)))) :
    Intv.Match (leftSide e c d₀).coeff (rightSide e c d₀).coeff
      (sigma d₀ e.d (logRatio c)) w (margin c (B e c) F H)
        (score (rowZ e c F H) (rowV e c F H)) := by
  obtain ⟨hu,hv,hw⟩ := margins hL hR
  have hp := hL.centered_eq _ hL.low
  have hx := hL.centered_eq _ hL.high
  have hy := hR.centered_eq _ hR.low
  have hs := hR.centered_eq _ hR.high
  simp only [one_mul,neg_one_mul] at hp hx hy hs
  refine ⟨hu.le,?_,hv.le,
    disp_score hL.fbar_eq hR.fbar_eq hp,
    disp_score hL.fbar_eq hR.fbar_eq hx,?_,?_⟩
  · rw [←hw];linarith only [hl]
  · have ht := disp_score hR.fbar_eq hL.fbar_eq hy
    rw [show ∀ a b : ℝ, 1-a-b=1-b-a by intro _ _;ring] at ht
    exact ht
  have ht := disp_score hR.fbar_eq hL.fbar_eq hs
  rw [show ∀ a b : ℝ, 1-a-b=1-b-a by intro _ _;ring] at ht
  exact ht

#print axioms rank_input
end AppendixE.Odds.Arc
