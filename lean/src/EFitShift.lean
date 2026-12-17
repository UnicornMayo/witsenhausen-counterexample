import EFitRayCredit

/-! A direct secant transfer. Use the larger of the lowest tested height
and the affine shift paid for by the hinge. No inverse branch or density
ratio derivative is used. -/
noncomputable section
namespace AppendixE.Fit.Stop
open Real MeasureTheory Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200

def earlyL (h : ℝ) := 3.760+3.215*(h-6.55)+0.55*(h-6.55)^2
def lateL (h : ℝ) := 4.90+(h-7.70)/0.27
def needed (L : ℝ → ℝ) (h : ℝ) := exp (L h+0.0107/2)
def chase (L : ℝ → ℝ) (A h : ℝ) := needed L h - A/0.014*h

theorem chase_convex (L : ℝ → ℝ) (A : ℝ) (hL : ConvexOn ℝ univ L) :
    ConvexOn ℝ univ (chase L A) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hu
  have h := hL.2 hx hy ha hb hu
  have hm := convexOn_exp.2 (mem_univ (L x+0.0107/2)) (mem_univ (L y+0.0107/2)) ha hb hu
  simp only [smul_eq_mul] at h hm ⊢
  have ht : L (a*x+b*y)+0.0107/2 ≤ a*(L x+0.0107/2)+b*(L y+0.0107/2) := by
    linarith only [hu,h]
  unfold chase needed
  linarith only [(exp_le_exp.mpr ht).trans hm]

theorem earlyL_convex : ConvexOn ℝ univ earlyL := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hu
  simp only [smul_eq_mul,earlyL]
  rw [show a=1-b by linarith only [hu]] at ha ⊢
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

theorem lateL_convex : ConvexOn ℝ univ lateL := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b _ _ hu
  simp only [smul_eq_mul,lateL]
  rw [show a=1-b by linarith only [hu]]
  exact le_of_eq (by ring)

theorem anchor {L : ℝ → ℝ} {A H h u n v : ℝ} (hl : needed L h ≤ n)
    (hu : v ≤ needed L u) (_hm : u ≤ H)
    (hs : v*(L H-L u) ≥ A/0.014*(H-u)) (hL : L u ≤ L H)
    (hn : n + A/0.014*(u-h) ≤ v) :
    chase L A h ≤ chase L A H := by
  have he : needed L u*(L H-L u+1) ≤ needed L H := by
    unfold needed
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp (L H-L u)) (exp_pos _).le).trans_eq ?_
    rw [←exp_add,show L u+0.0107/2+(L H-L u)=L H+0.0107/2 by ring]
  unfold chase
  linarith only [hl,hu,hs,hn,he,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hL)]

theorem early_anchor {H : ℝ} (h : 6.13 ≤ H) : chase earlyL 0.38 6 ≤ chase earlyL 0.38 H := by
  have h₀ : needed earlyL 6 ≤ 8.72 := by
    unfold needed earlyL; apply Band.upper 3 <;> norm_num
  have h₁ : 12.30 ≤ needed earlyL 6.13 := by
    have hh := Scalar.E6 1.256035 (by norm_num)
    have ht := pow_le_pow_left₀ (by norm_num) hh 2
    rw [←exp_nat_mul] at ht
    unfold needed earlyL
    norm_num at ht ⊢
    linarith only [ht]
  apply anchor h₀ h₁ h
  · unfold earlyL;linarith only [h,sq_nonneg (H-6.13)]
  · unfold earlyL;linarith only [h,sq_nonneg (H-6.13)]
  norm_num

theorem late_anchor {H : ℝ} (h : 7.38 ≤ H) : chase lateL 0.21 7.241 ≤ chase lateL 0.21 H := by
  have h₀ : needed lateL 7.241 ≤ 24.75 := by
    unfold needed lateL;apply Band.upper 4 <;> norm_num
  have h₁ : 30 ≤ needed lateL 7.38 := by
    have hh := Scalar.E6 1.85 (by norm_num)
    have ht := pow_le_pow_left₀ (by norm_num) hh 2
    rw [←exp_nat_mul] at ht
    unfold needed lateL
    exact le_trans (le_trans (by norm_num) ht) (exp_le_exp.mpr (by norm_num))
  apply anchor h₀ h₁ h
  · unfold lateL;rw [show (H-7.70)/0.27=(H-7.70)*100/27 by ring];linarith only [h]
  · unfold lateL;rw [show (H-7.70)/0.27=(H-7.70)*100/27 by ring];linarith only [h]
  norm_num

def ScalarTest (L : ℝ → ℝ) (l r P A : ℝ) :=
  ∀ h ∈ Icc l r, ∀ t : ℝ, 3.80 ≤ t → 0 < P+A*(h-t) →
    ∃ b : ℝ, 0.375*t/2 ≤ b ∧ b ≤ L h ∧ P+A*(h-t) ≤ lowerBinary t b

theorem transfer {L : ℝ → ℝ} {l r A P z p q a H : ℝ}
    (hc : ConvexOn ℝ univ L) (ht : ScalarTest L l r P A) (hA : 0 < A) (ha : 0 < a)
    (hh : H ∈ Icc l r) (hm : a*needed L l ≤ mass p q)
    (hM : a*needed L H ≤ mass (z-3.18) q) (hj : chase L A l ≤ chase L A H) :
    Feasible z p q a H P A := by
  let h := max l (H-debit z p/(A*a))
  have hd : 0 ≤ debit z p := mul_nonneg (by norm_num) (le_max_right _ _)
  have hl : l ≤ h := le_max_left _ _
  have hu : h ≤ H := max_le hh.1 (sub_le_self _ (div_nonneg hd (by positivity)))
  have hg : A*a*(H-h) ≤ debit z p := by
    have hh' := le_max_right l (H-debit z p/(A*a))
    rw [mul_comm,←le_div_iff₀ (by positivity : 0 < A*a)]
    change H-debit z p/(A*a) ≤ h at hh'
    linarith only [hh']
  have hv : a*needed L h ≤ mass p q := by
    rcases _root_.le_total (H-debit z p/(A*a)) l with hi|hi
    · rw [show h=l from max_eq_left hi];exact hm
    have hi' := (chase_convex L A hc).le_max_of_mem_Icc (mem_univ l) (mem_univ H) ⟨hl,hu⟩
    rw [max_eq_right hj] at hi'
    have he : A*a*(H-h)=debit z p := by
      rw [show h=H-debit z p/(A*a) from max_eq_right hi,sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]
    unfold chase at hi'
    rw [show A/0.014=A*500/7 by ring] at hi'
    unfold mass at hM ⊢
    unfold debit at he
    linarith only [hM,he,le_max_left (G p-G (z-3.18)) 0,mul_le_mul_of_nonneg_left hi' ha.le]
  have he : L h ≤ log (mass p q/a)-0.0107/2 := by
    have hh' : exp (L h+0.0107/2) ≤ mass p q/a := by
      rw [le_div_iff₀ ha,mul_comm];exact hv
    rw [le_sub_iff_add_le]
    exact (le_log_iff_exp_le ((exp_pos _).trans_le hh')).mpr hh'
  refine ⟨ha,h,hu,hg,?_⟩
  intro t ht' ht''
  obtain ⟨b,h₁,h₂,h₃⟩ := ht h ⟨hl,hu.trans hh.2⟩ t ht' ht''
  exact ⟨b,h₁,h₂.trans he,h₃⟩

#print axioms transfer
#print axioms early_anchor
#print axioms late_anchor
end AppendixE.Fit.Stop
