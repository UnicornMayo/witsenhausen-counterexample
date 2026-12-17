import APairSeries
import AElement
noncomputable section
namespace AppendixA.Pair
open Real
set_option maxHeartbeats 1500000

/-- Pricing the symmetric pair before and after a common deletion. -/
theorem aggregate {r b V G h T L P N Dp Dm β up um Δ : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (hr : 0 < r)
    (hg : 0 < G) (hT : 0 < T) (hL : 0 < L)
    (hp : 0 < Dp) (hn : 0 < Dm)
    (hV : 0 ≤ V) (hv : V < 1)
    (ep : (Dp-β)*b = β*G*(1+V)) (em : (Dm-β)*b = β*G*(1-V))
    (hp' : P = up^2/Dp) (hn' : N = um^2/Dm)
    (H : P+N ≤ 4*Δ)
    (Hr : r*V^2*(P+N)-V*(P-N) ≤ (r-1)*(P+N))
    (Hc : r*2*Δ*(T*L) ≤ 1.062*h^2*G) :
    0 < Dp-β ∧ 0 < Dm-β ∧
    (up^2/(Dp-β)-up^2/Dp + (um^2/(Dm-β)-um^2/Dm))/2 ≤ 1.062*b*(h^2/T)/L := by
  have hvp : 0 < 1+V := by linarith
  have hvm : 0 < 1-V := by linarith
  have H1 : 0 < Dp-β := pos_of_mul_pos_left (ep.symm ▸ (by positivity : 0 < β*G*(1+V))) hb.le
  have H2 : 0 < Dm-β := pos_of_mul_pos_left (em.symm ▸ (by positivity : 0 < β*G*(1-V))) hb.le
  refine ⟨H1,H2,?_⟩
  have h1 : up^2/(Dp-β)-up^2/Dp = b/G * (P/(1+V)) := by
    rw [hp']
    field_simp
    linarith only [congrArg (fun v => up^2*v) ep]
  have h2 : um^2/(Dm-β)-um^2/Dm = b/G * (N/(1-V)) := by
    rw [hn']
    field_simp
    linarith only [congrArg (fun v => um^2*v) em]
  rw [h1,h2,← mul_add,mul_div_assoc]
  have hm : (P/(1+V)+N/(1-V))/2 ≤ r*(2*Δ) := by
    apply le_trans (b := r*((P+N)/2))
    · field_simp
      linarith only [Hr]
    · exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
  field_simp
  linarith only [Hc]

theorem paid {D d h z q P N E : ℝ} (he : D^2-z^2=E^2)
    (hz : z=h+d) (hh : 0 ≤ h) (hd : 0 ≤ d) (hD : 1 ≤ D-d)
    (hq : 0 ≤ q) (hE : 1-E^2 ≤ 2*q)
    (hp : P*(D+d) = (D-1+z)^2) (hn : N*(D-d) = (D-1-z)^2) :
    P+N ≤ 4*(D-1+q) := by
  have hDD : 1 ≤ D := by linarith
  have hi : D ≤ (D+d)*(D-d) := by
    linarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ D+d by linarith)]
  apply le_of_mul_le_mul_right _ (show 0 < (D+d)*(D-d) by linarith)
  rw [show (P+N)*((D+d)*(D-d)) = (P*(D+d))*(D-d)+(N*(D-d))*(D+d) by ring,hp,hn]
  subst z
  linarith only [mul_nonneg (mul_nonneg hh hd) (sub_nonneg.mpr hDD),
    mul_le_mul_of_nonneg_right hE (show 0 ≤ D by linarith),
    mul_le_mul_of_nonneg_left hi hq,congrArg (fun a => D*a) he]

theorem straight {D d h z P N β : ℝ}
    (hz : z=h+d) (hh : 0 < h) (hd : 0 ≤ d) (hD : 1 ≤ D-d)
    (hβ : 0 ≤ β) (hc : D-1 < z)
    (hp : P*(D+d) = (D-1+z)^2) (hn : N*(D-d) = (D-1-z)^2)
    (he : d*z < (D-1)*(D-β)) (hP : 0 ≤ P+N) :
    0 < D-β ∧ d/(D-β) < 1 ∧ d/(D-β)*(P+N) ≤ P-N := by
  have ha : 0 ≤ D-1 := by linarith
  have hz' : 0 < z := by linarith
  have he' := lt_of_le_of_lt (mul_nonneg hd hz'.le) he
  have hb := pos_of_mul_pos_right he' ha
  have hv : d/(D-β)*z < D-1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hb]
    exact he
  have hv' : d/(D-β) < 1 := by
    apply lt_of_mul_lt_mul_right _ hz'.le
    linarith
  refine ⟨hb,hv',?_⟩
  apply le_of_mul_le_mul_right _ hz'
  refine le_trans (b := (D-1)*(P+N)) ?_ ?_
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hv.le hP
  have hAD : 0 ≤ (D-1)*D-z*d := by
    linarith [mul_nonneg ha hβ]
  have hx : 0 ≤ (z-(D-1))*(z+(D-1)) := by apply mul_nonneg <;> linarith
  apply le_of_mul_le_mul_right _ (show 0 < (D+d)*(D-d) by apply mul_pos <;> linarith)
  linarith only [congrArg (fun v => v*(D-d)*(z-(D-1))) hp,
    congrArg (fun v => v*(D+d)*(z+(D-1))) hn, mul_nonneg hx hAD]

theorem drift {D d h z P N q : ℝ}
    (hz : z=h+d) (hh : 0 < h) (hd : 0 ≤ d) (hD : 1 ≤ D-d)
    (hP : 0 ≤ P+N)
    (hp : P*(D+d) = (D-1+z)^2) (hn : N*(D-d) = (D-1-z)^2)
    (hb : P+N ≤ 4*(D-1+q))
    (hu : q*z ≤ (2/15+q/6)*h*(D-1+q))
    (hc : 13/15*(1-h^2/2)*D ≤ 13/15-q/6)
    (hu' : q ≤ 0.106) :
    13/15*(1-h^2/2)*h*(P+N) ≤ P-N := by
  have hx : 0 ≤ 13/15*h-q/6*h+d := by
    linarith [mul_le_mul_of_nonneg_right hu' hh.le]
  apply le_of_mul_le_mul_right _ (show 0 < D by linarith)
  have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg hh.le hP)
  rw [show 13/15*(1-h^2/2)*h*(P+N)*D =
    13/15*(1-h^2/2)*D*(h*(P+N)) by ring]
  apply le_trans h1
  rw [show (P-N)*D = 4*z*(D-1)-d*(P+N) by linarith only [hp,hn]]
  subst z
  have h2 := mul_le_mul_of_nonneg_left hb hx
  linarith only [h2,hu]

end AppendixA.Pair
