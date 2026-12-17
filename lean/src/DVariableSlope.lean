import DCurvature
/-! Recover the numerical curvature estimate from the general result and
use it in the short-branch slope calculation. -/
noncomputable section
namespace AppendixD.Variable
open Real Set MeasureTheory ProbabilityTheory AppendixA Bayes
set_option maxHeartbeats 2000000

theorem law_eq : μ (5/4) = NormalTail.μ := by
  unfold μ NormalTail.μ
  congr 1
  ext z
  unfold NormalTail.ρ NormalTail.tilt NormalTail.φ NormalTail.c tilt q phi
  rw [show π / ((1:ℝ)/2) = 2*π by ring,show -(1/2:ℝ)*z^2 = -z^2/2 by ring]
  congr 1
  ring

theorem D_eq : D (5/4) = Slope.D := by
  ext z
  unfold D q Slope.D
  norm_num

lemma oriented {k : ℝ} (hk : k = 18/5 ∨ k = 19/4) :
    delta (5/4) Gap.W k ≤ Gap.cost k + 1/20000 := by
  have hmin : 18/5 ≤ k := by rcases hk with rfl|rfl <;> norm_num
  let _ := NormalTail.probability
  have htail : (∫ z, tail (5/4) k z ∂μ (5/4)) ≤ 1/25000 := by
    unfold tail
    rw [law_eq,D_eq]
    exact (Slope.small_tail hmin NormalTail.gaussian.hZ NormalTail.gaussian.tail).2
  have hc : sSup (fees (5/4) Gap.W k) ≤ Gap.cost k := by
    apply csSup_le
    · exact (nonempty_Icc.mpr (by norm_num [Gap.W] : 0 ≤ Gap.W)).image _
    rintro _ ⟨d,hd,rfl⟩
    have he : J (5/4) Gap.W k d = Gap.J NormalTail.μ k d := by
      unfold J Gap.J
      rw [law_eq,D_eq]
    dsimp only
    rw [he]
    rcases hk with rfl|rfl
    · simpa [Gap.cost] using (Gap.sharp hd.1 hd.2).1
    · simpa [Gap.cost,show (19/4:ℝ) ≠ 18/5 by norm_num] using (Gap.sharp hd.1 hd.2).2
  unfold delta
  linarith only [htail,hc]

theorem two_costs {k l : ℝ} (h : Gap.order k l) :
    delta (5/4) Gap.W l + delta (5/4) Gap.W k < 0.032 := by
  have hk := oriented (h.imp And.left And.left)
  have hl := oriented (h.symm.imp And.right And.right)
  have he : Gap.cost k + Gap.cost l = 0.0318 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Gap.cost]
  linarith only [hk,hl,he]

variable {S g g₀ σ σ' : ℝ → ℝ} {L U y x k l : ℝ}
theorem branch_curvature {a b s : ℝ} (hp : source (Icc L U) ≠ 0)
    (hf : Fitted source S g) (hg : Fitted (group L U) S g₀)
    (h : Band (group L U) S a b) (hs : s ∈ Icc a b)
    (hw : b-a ≤ Gap.W) (hd : Separated S L U a b k l) :
    2 - 4*n (group L U) S g₀ s - 0.032 ≤ curve g s + 1.25*risk g s := by
  have he : g = fit source S := funext hf.mean
  have he' : g₀ = fit (group L U) S := funext hg.mean
  have hh := hd.1
  have hgaps : 2*Gap.W < k ∧ 2*Gap.W < l := by
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Gap.W]
  have hv := slow_restricted (r:=5/4) le_rfl measurableSet_Icc hp h hs hw hgaps.1 hgaps.2 hd.2
  rw [he,he']
  unfold group
  dsimp only at hv
  linarith only [hv, two_costs hd.1]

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
  have hr := branch_curvature (group_positive h.interval) hf hg hb hs hw' hd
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


theorem slope_separated (hs : Measurable S) (h : Short S (fit source S) σ σ' L U y)
    (hd : Separated S L U (σ L) (σ U) k l) :
    sSup (σ' '' Icc L U) < 0.041+0.033*risk (fit source S) y :=
  slope_sup h (fitted_source hs) (fitted_group h.interval hs) hd
end AppendixD.Variable
