import EEndConclude
import EComplete

/-! Exact outward credit and transition from a reference switch estimate
to the full physical endpoint price. -/
noncomputable section
namespace AppendixE.End.Ref
open MeasureTheory Real Set AppendixD.Bayes
set_option maxHeartbeats 2400000

theorem exterior17 {z x : ℝ} (hl : 17 ≤ z) (hx : x ≤ z+4.81) :
    Price.exterior z x = lateI z x := by
  have hh (t : ℝ) :
      max (7.695+0.23*(x-z-3.50)-0.21/0.16-(t-z)) 0 * γ t =
        (Iic (cap z x)).indicator (fun a => (cap z x-a)*γ a) t := by
    rw [show 7.695+0.23*(x-z-3.50)-0.21/0.16-(t-z) = cap z x-t by unfold cap Term.T;ring]
    by_cases ht : t ≤ cap z x
    · rw [indicator_of_mem (show t ∈ Iic (cap z x) from ht),max_eq_left (by linarith)]
    rw [indicator_of_notMem (show t ∉ Iic (cap z x) from ht),max_eq_right (by linarith),zero_mul]
  unfold Price.exterior
  simp only [ite_eq_right hl.not_gt]
  rw [lateI_eq,AppendixD.Force.gamma_int measurableSet_Ici,
    integral_Ici_eq_integral_Ioi,intervalIntegral.integral_of_le (cap_le hx)]
  change 0.21*(∫ t in Ioi x, max (7.695+0.23*(x-z-3.50)-0.21/0.16-(t-z)) 0 * γ t) = _
  simp_rw [hh]
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]

theorem tail_surv (x : ℝ) : Short.surv x = tail x := by
  rw [tail_eq,←Short.surv_Q,show 5*(x/5)=x by ring]

theorem final_switch {e : Edge} (he : Physical e) :
    e.w ≤ 26 ∧ e.w-4.81 ≤ e.q ∧ e.q ≤ e.w-1.90 ∧
    e.w+2.16 ≤ e.s ∧ e.s ≤ e.w+4.81 := by
  have hl := he.1.link
  exact ⟨by linarith [hl.mean.2,hl.spacing.2],by linarith [hl.right.2],
    by linarith [hl.right.1], he.box 2⟩

theorem terminal_le {e : Edge} (he : Physical e) (hl : 7.30 ≤ e.w) {ε : ℝ}
    (hδ : ∀ x ∈ uIcc (left e.w) e.q, |δ e.w x| ≤ ε)
    {I : ℝ → ℝ} (hI : I e.s ≤ Price.exterior e.w e.s) :
    terminal e.w (εBound e.w ε) I e.s ≤ Price.finalPrice e := by
  obtain ⟨hu,hp,_⟩ := final_switch he
  have hr := removal_debit hl hu hp hδ
  have hc := (δ_cont e.w).mul gammaCont
  have hs : residual γ (δ e.w) e.q (left e.w)+residual γ (δ e.w) (left e.w) e.s =
      residual γ (δ e.w) e.q e.s :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  rw [Price.finalPrice,Price.strip,terminal,tail_surv]
  unfold residual at *
  linarith only [hr,hs,hI]

theorem debit17 {z p : ℝ} (hl : 17 ≤ z) (hu : z ≤ 26) (h : Late.Outgoing z)
    (hp : z-4.81 ≤ p) (hp' : p ≤ z-1.90) :
    ∀ x ∈ uIcc (left z) p, |δ z x| ≤ 0.0005 := by
  have hz : |z| ≤ 26 := by rw [abs_of_nonneg (by linarith)];exact hu
  have hh := (removal_late hz h.atomic h.second h.third h.moment).2
  obtain ⟨h₁,h₂⟩ := Late.center17 hl hu
  have ht : left z ≤ z-1.90 := by
    unfold left
    linarith [floor (-z)]
  have hs : z-4.81 ≤ left z := by linarith [left17 hl hu]
  intro x hx
  have h₃ := le_trans (le_min hs hp) hx.1
  have h₄ := le_trans hx.2 (max_le ht hp')
  apply hh
  rw [v,abs_mul]
  exact (mul_le_mul (k_bound hz) (show |x-b z| ≤ 4.2 by rw [abs_le];constructor <;> linarith)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem final17 {e : Edge} (he : Physical e) (hl : 17 ≤ e.w)
    (h : Late.Outgoing e.w) (i : Late.Incoming e.w) :
    -1.46/1000000 ≤ Price.finalPrice e := by
  obtain ⟨hu,hp,hp',hx,hx'⟩ := final_switch he
  have hc := terminal_le he (by linarith) (debit17 hl hu h hp hp')
    (I:=lateI e.w) (exterior17 hl hx').ge
  linarith only [hc,Late.terminal17 hl hu h i hx hx']

#print axioms terminal_le
#print axioms final17
end AppendixE.End.Ref
