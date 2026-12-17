import EFitPortal

/-! At each observation the two directed estimates dominate a common
estimate. The latter can be replaced by the fitted pair estimate. -/
noncomputable section
namespace AppendixE.Fit
open Real MeasureTheory Set AppendixA AppendixD
set_option maxHeartbeats 3500000
set_option maxRecDepth 7600

theorem split_point {t g h a b : ℝ} (ht : |t| ≤ 0.38) (hd : 5.8 ≤ g+h)
    (ha : g ≤ a) (hb : h ≤ b ∧ (b=h ∨ b ≤ 0.38)) :
    (t-(a+h-b))^2 ≤ (t-a)^2 := by
  rcases hb.2 with he|he
  · rw [he,add_sub_cancel_right]
  rw [←neg_sq (t-(a+h-b)),←neg_sq (t-a)]
  exact sq_le_sq' (by linarith only [(abs_le.mp ht).2,hd,ha,he,hb.1]) (by linarith only [hb.1])

theorem Pair.split_estimate (P : Pair) (M N : Law) (g h : ℝ → ℝ) (l r : Bool)
    (he : ∀ y, g y+h (P.d-y)=P.d) (y : ℝ) :
    P.loss M N (P.fit M N) y ≤
      P.m*M.observe (M.send l g) y + P.n*N.observe (N.send r h) (P.d-y) := by
  let a := M.send l g y
  let b := N.send r h (P.d-y)
  let w := a+h (P.d-y)-b
  have ha := M.send_floor l g y
  have hb := N.send_floor r h (P.d-y)
  have hh : 5.8 ≤ g y+h (P.d-y) := (he y).symm ▸ P.lo
  have hk : 5.8 ≤ h (P.d-y)+g y := by linarith
  have hw : P.d-w=b+g y-a := by unfold w; linarith only [he y]
  have ht : P.loss M N (P.fit M N) y ≤ P.loss M N (fun _ => w) y := by
    rw [←sub_nonneg,P.loss_identity]
    exact mul_nonneg (P.mass_pos _ _ _).le (sq_nonneg _)
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ P.pm.le)
    (mul_le_mul_of_nonneg_left ?_ P.pn.le))
  · unfold Law.observe
    apply integral_mono_ae (M.int (by unfold phi;fun_prop)) (M.int (by unfold phi;fun_prop))
    filter_upwards [M.support] with t ht'
    exact mul_le_mul_of_nonneg_right (split_point ht' hh ha.1 hb) (phi_pos _).le
  unfold Law.observe
  apply integral_mono_ae (N.int (by unfold phi;fun_prop)) (N.int (by unfold phi;fun_prop))
  filter_upwards [N.support] with t ht'
  rw [P.rev_phi,show (P.d-t-w)^2=(t-(P.d-w))^2 by ring,hw]
  exact mul_le_mul_of_nonneg_right (split_point ht' hk hb.1 ha) (phi_pos _).le

theorem Pair.directed (P : Pair) (M N : Law) {g h : ℝ → ℝ} (hg : Estimator g) (hh : Estimator h)
    (l r : Bool) (he : ∀ y, g y+h (P.d-y)=P.d) :
    P.m*P.fee M (eta P.d)+P.n*P.rev.fee N (eta P.d) ≤
      P.m*M.budget true l g+P.n*N.budget true r h := by
  have hl := M.observe_avg (M.send_est l hg)
  have hr := N.observe_avg (N.send_est r hh)
  have hf := (P.refit M N).2.1
  have hu : (∫ y, P.loss M N (P.fit M N) y) ≤
      ∫ y, P.m*M.observe (M.send l g) y + P.n*N.observe (N.send r h) (P.d-y) :=
    integral_mono hf ((hl.1.const_mul _).add ((hr.1.comp_sub_left _).const_mul _))
      (P.split_estimate M N g h l r he)
  rw [integral_add (hl.1.const_mul _) ((hr.1.comp_sub_left _).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub_left_eq_self,hl.2,hr.2] at hu
  have ht := P.adjacent M N (eta_bound P) (eta_bound P) _ hf
  simp only [Law.budget,ite_true]
  linarith only [hu,ht]

theorem portal_pair {e : Edge} (he : Physical e) (l r : Slot) (M N : Law)
    {g : ℝ → ℝ} (hg : Estimator g) :
    Price.netPrice e ≤
      portal (outgoing he) l e.z e.p e.q M g +
      portal (incoming he) r (-e.w) (-e.s) (-e.q) N (reflect g) := by
  have hi := (pairOf he).directed M N (shift_est hg e.z)
    (shift_est (reflect_estimator hg) (-e.w)) l.active r.active
    (fun y => by
      simp only [shift,reflect,show (pairOf he).d=e.w-e.z from rfl,
        show -(-e.w+(e.w-e.z-y))=e.z+y by ring];ring)
  change mass e.p e.q*(outgoing he).gross M + mass e.q e.s*(incoming he).gross N ≤
    mass e.p e.q*M.budget (outgoing he).active l.active (shift g e.z)+
    mass e.q e.s*N.budget (incoming he).active r.active (shift (reflect g) (-e.w)) at hi
  rw [price_eq he,portal,portal,Band.mass_refl]
  unfold Slot.net
  rw [mirror_debit]
  linarith only [hi]

#print axioms Pair.directed
#print axioms portal_pair
end AppendixE.Fit
