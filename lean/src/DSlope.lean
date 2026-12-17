import DSlopeEnergy
import DSlopeRestriction
import DSlopeAverage
import DSlopeScalar

/-! The D.3 slope estimate, for either ordering of the two exterior gaps.
The continuous branch and the actual sender agree only in the interior.
All instances of the fitted-estimator hypotheses come from Section 2. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 2000000

variable {S g g₀ σ σ' : ℝ → ℝ} {L U y x p k l : ℝ}

theorem slope_at_max (h : Short S g σ σ' L U y) (hf : Fitted source S g)
    (hg : Fitted (group L U) S g₀)
    (hd : Separated S L U (σ L) (σ U) k l)
    (hx : x ∈ Icc L U) (hmax : ∀ w ∈ Icc L U, σ' w ≤ σ' x) :
    σ' x < 0.041+0.033*risk g y := by
  let _ := group_prob h.interval
  let p := σ' x
  let v := n (group L U) S g₀ (σ x)
  have hp : 0 ≤ p := h.nonneg hx
  have hs := h.in_band hx
  have hb := h.band hf.measurable
  obtain ⟨hw,hvp,hw'⟩ := h.width hmax
  have hr := restricted (group_positive h.interval) hf hg hb hs hw' hd
  have hinv := h.inverse hf.regular hx
  have hv : 4*(v+v^2) ≤ ((219/25)*min p 0.133)^2 := by
    rw [show (219/25:ℝ) = 8.76 by norm_num]
    exact (hg.diameter hb _).trans (pow_le_pow_left₀ hw hvp 2)
  have hsmall : p < 3/50 := by
    apply Speed.coarse hv
    have he : 2.048-3/8-4*v ≤ 0.08+curve g (σ x) := by
      unfold v
      linarith only [hr,h.short x hx]
    exact (mul_le_mul_of_nonneg_left he hp).trans (by change σ' x*_ ≤ _; linarith only [hinv])
  have hwidth : σ U-σ L ≤ 8.76*0.06 := by
    have ht : min p 0.133 ≤ 0.06 := (min_le_left _ _).trans (by linarith)
    exact hvp.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hav : actionVar S L U ≤ p^2*5.81 :=
    (h.action_var hf.measurable hmax).trans
      (mul_le_mul_of_nonneg_left (state_581 h.interval h.length) (sq_nonneg _))
  have hn : v ≤ exp ((σ U-σ L)^2)*(p^2*5.81) :=
    (n_bound hg hb hs (∫ u, S u ∂group L U)).trans
      (mul_le_mul_of_nonneg_left hav (exp_pos _).le)
  have hvar : 4*v ≤ 32*p^2 := by
    linarith only [hn,mul_le_mul_of_nonneg_right (Speed.scale hw hwidth).le (sq_nonneg p)]
  have he' : 2.048-p-32*p^2-5/4*risk g y ≤ 0.08+curve g (σ x) := by
    have hm : risk g (σ x) ≤ risk g y + 0.04*p*4.40^2 := h.movement hf.regular hmax hx
    unfold v at hvar
    linarith only [hvar,hm,hr,hp]
  exact Speed.fine (risk_nonneg _ _) (by linarith only [h.low]) hsmall.le
    ((mul_le_mul_of_nonneg_left he' hp).trans (by change σ' x*_ ≤ _; linarith only [hinv]))

theorem slope_max (h : Short S g σ σ' L U y) (hf : Fitted source S g)
    (hg : Fitted (group L U) S g₀)
    (hd : Separated S L U (σ L) (σ U) k l) :
    ∃ x ∈ Icc L U, (∀ z ∈ Icc L U, σ' z ≤ σ' x) ∧ σ' x < 0.041+0.033*risk g y := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.interval.le) h.cont
  have hmax : ∀ z ∈ Icc L U, σ' z ≤ σ' x := fun _ hz => hm hz
  exact ⟨x,hx,hmax,slope_at_max h hf hg hd hx hmax⟩

theorem slope_sup (h : Short S g σ σ' L U y) (hf : Fitted source S g)
    (hg : Fitted (group L U) S g₀)
    (hd : Separated S L U (σ L) (σ U) k l) :
    sSup (σ' '' Icc L U) < 0.041+0.033*risk g y := by
  obtain ⟨x,hx,hm,hx'⟩ := slope_max h hf hg hd
  have he : IsGreatest (σ' '' Icc L U) (σ' x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hm z hz⟩
  rwa [he.csSup_eq]

theorem slope_bound (h : Short S g σ σ' L U y) (hf : Fitted source S g)
    (hg : Fitted (group L U) S g₀)
    (hd : Separated S L U (σ L) (σ U) k l) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 0.041+0.033*risk g y ∧
      ∀ x ∈ Icc L U, |σ x-y| ≤ p*|x-y| ∧ σ' x ≤ p := by
  obtain ⟨z,hz,hm,hz'⟩ := slope_max h hf hg hd
  refine ⟨σ' z,h.nonneg hz,hz',fun x hx => ⟨?_,hm x hx⟩⟩
  simpa only [h.fixed] using h.lip hm hx h.center

theorem action_bound (h : Short S g σ σ' L U y) (hf : Fitted source S g)
    (hg : Fitted (group L U) S g₀)
    (hd : Separated S L U (σ L) (σ U) k l) :
    actionVar S L U ≤ (0.041+0.033*risk g y)^2*stateVar L U := by
  obtain ⟨z,_,hm,hz'⟩ := slope_max h hf hg hd
  exact h.action_var hf.measurable (fun x hx => (hm x hx).trans hz'.le)

#print axioms restricted
#print axioms slope_sup
#print axioms slope_bound
#print axioms action_bound
end AppendixD.Bayes
