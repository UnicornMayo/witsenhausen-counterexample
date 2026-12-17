import DSlopeBranch

/-! An upper bound on risk along the branch, and contraction of the
conditional variance by a Lipschitz sender on the interior. -/
noncomputable section
namespace AppendixD.Bayes
open Real Set MeasureTheory ProbabilityTheory AppendixA
set_option maxHeartbeats 2000000
variable {S g σ σ' : ℝ → ℝ} {L U y x p : ℝ}

theorem Short.movement (h : Short S g σ σ' L U y) (hg : Estimator g)
    (hmax : ∀ x ∈ Icc L U, σ' x ≤ p) (hx : x ∈ Icc L U) :
    risk g (σ x) ≤ risk g y+0.04*p*4.40^2 := by
  let B := fun w => 0.04*p*(w-y)^2-risk g (σ w)
  let B' := fun w => 0.08*(p*(w-y)-(w-σ w)*σ' w)
  have hd (w : ℝ) (hw : w ∈ Icc L U) : HasDerivWithinAt B (B' w) (Icc L U) w := by
    have h1 := ((((hasDerivAt_id' w).sub_const y).pow 2).const_mul (0.04*p)).hasDerivWithinAt
      (s:=Icc L U)
    have h2 := (hg.risk_diff (σ w)).comp_hasDerivWithinAt w (h.smooth w hw)
    exact (h1.sub h2).congr_deriv (by
      unfold B'
      rw [h.stationary w hw]
      norm_num
      ring)
  have hc : ContinuousOn B (Icc L U) := fun w hw => (hd w hw).continuousWithinAt
  have hmin : B y ≤ B x := by
    rcases le_total x y with hxy|hxy
    · have hs : Icc L y ⊆ Icc L U := Icc_subset_Icc le_rfl h.center.2
      have hm : AntitoneOn B (Icc L y) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hc.mono hs)
          (f':=B') (fun w hw => (hd w (hs (interior_subset hw))).mono
            (interior_subset.trans hs))
        intro w hw
        have hw' : w ∈ Icc L y := interior_subset hw
        have hsg := h.ordered (hs hw') h.center hw'.2
        rw [h.fixed] at hsg
        unfold B'
        linarith only [mul_nonneg (sub_nonneg.mpr hsg) (h.nonneg (hs hw')),
          mul_nonneg (sub_nonneg.mpr (hmax w (hs hw'))) (sub_nonneg.mpr hw'.2)]
      exact hm ⟨hx.1,hxy⟩ (right_mem_Icc.mpr h.center.1) hxy
    · have hs : Icc y U ⊆ Icc L U := Icc_subset_Icc h.center.1 le_rfl
      have hm : MonotoneOn B (Icc y U) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hc.mono hs)
          (f':=B') (fun w hw => (hd w (hs (interior_subset hw))).mono
            (interior_subset.trans hs))
        intro w hw
        have hw' : w ∈ Icc y U := interior_subset hw
        have hsg := h.ordered h.center (hs hw') hw'.1
        rw [h.fixed] at hsg
        unfold B'
        linarith only [mul_nonneg (sub_nonneg.mpr hsg) (h.nonneg (hs hw')),
          mul_nonneg (sub_nonneg.mpr (hmax w (hs hw'))) (sub_nonneg.mpr hw'.1)]
      exact hm (left_mem_Icc.mpr h.center.2) ⟨hxy,hx.2⟩ hxy
  have hp : 0 ≤ p := (h.nonneg hx).trans (hmax x hx)
  have hh : (x-y)^2 ≤ 4.40^2 := sq_le_sq' (by linarith [hx.1,h.radii.1])
    (by linarith [hx.2,h.radii.2])
  unfold B at hmin
  rw [h.fixed] at hmin
  linarith only [hmin,mul_le_mul_of_nonneg_left hh hp]

def actionVar (S : ℝ → ℝ) (L U : ℝ) :=
  ∫ x, (S x - (∫ v, S v ∂group L U))^2 ∂group L U

theorem variance_lip (h : L < U) (hs : Measurable S)
    (he : EqOn S σ (Ioo L U)) (hc : ContinuousOn σ (Icc L U))
    (hl : ∀ x ∈ Icc L U, ∀ z ∈ Icc L U, |σ x-σ z| ≤ p*|x-z|) :
    actionVar S L U ≤ p^2*stateVar L U := by
  let _ := group_prob h
  let c := ∫ z, z ∂group L U
  have hm : c ∈ Icc L U := (group_id L U).mean
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb : Band (group L U) S (-B) B := by
    refine ⟨hs,?_⟩
    filter_upwards [group_interior L U] with x hx
    rw [he hx]
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hB x (Ioo_subset_Icc_self hx))
  have hi : Integrable (fun x => (S x-σ c)^2) (group L U) :=
    hb.int (f:=fun v => (v-σ c)^2) (by fun_prop)
  have hj : Integrable (fun x => (x-c)^2) (group L U) :=
    (group_id L U).int (f:=fun v => (v-c)^2) (by fun_prop)
  have hh : (∫ x, (S x-σ c)^2 ∂group L U) ≤
      ∫ x, p^2*(x-c)^2 ∂group L U := by
    apply integral_mono_ae hi (hj.const_mul _)
    filter_upwards [group_interior L U] with x hx
    rw [he hx]
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hl x (Ioo_subset_Icc_self hx) c hm) 2
    rwa [sq_abs,mul_pow,sq_abs] at hp
  rw [hb.square,integral_const_mul] at hh
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh

theorem Short.action_var (h : Short S g σ σ' L U y) (hs : Measurable S)
    (hmax : ∀ x ∈ Icc L U, σ' x ≤ p) : actionVar S L U ≤ p^2*stateVar L U :=
  variance_lip h.interval hs h.agreement
    (fun w hw => (h.smooth w hw).continuousWithinAt) (fun _ hx _ hz => h.lip hmax hx hz)

#print axioms variance_lip
#print axioms Short.movement
end AppendixD.Bayes
