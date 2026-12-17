import EFitStopRule

/-! Integration over every discarded state. The only scalar obligations
in RayTests are the legal log-ratio and support estimates for the two
explicit terminal policies. -/
noncomputable section
namespace AppendixE.Fit.Stop
open Real MeasureTheory Set AppendixA AppendixD AppendixD.Bayes
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

variable {S g : ℝ → ℝ} {z p q y a A P h H : ℝ}

theorem beyond (q : ℝ) : ∀ᵐ x ∂source.restrict (Ici q), q < x := by
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  have hh : Ioi q =ᵐ[source] Ici q := source_ae.ae_le Ioi_ae_eq_Ici
  filter_upwards [hh] with x hx
  exact fun h => (show x ∈ Ioi q from Eq.mpr hx h)

theorem int_weight (hz : z ∈ Icc 7.30 17) (hu : 2.16 ≤ q-z) :
    IntegrableOn (fun x => weight (earlyH z (q-z)) (x-z)) (Ici q) source := by
  apply (integrable_const (0.38:ℝ)).mono_nonneg (by unfold weight;fun_prop)
  · exact (beyond q).mono fun x hx => (weight_bound hz hu (show q-z ≤ x-z by linarith)).1
  exact (beyond q).mono fun x hx => (weight_bound hz hu (show q-z ≤ x-z by linarith)).2

theorem early (hs : Response S g) (ho : Force.Optimal S g) (hr : Retained S g y p q z)
    (he : Last S g y q z) (hz : z < 17) (hu : 2.16 ≤ q-z)
    (hb : Feasible z p q (earlyA z q) (earlyH z (q-z)) 0.17 0.38) :
    Price.exterior z q - debit z p ≤
      (∫ x in Ici q, cost g x (S x) ∂source) + share S g p q := by
  obtain ⟨ha,h,hc,hd,ht⟩ := hb
  let v := earlyH z (q-z)-h+share S g p q/earlyA z q/0.38
  have hi := ho.finite.integrableOn (s:=Ici q)
  have hj : IntegrableOn (fun x => cost g x (S x)+0.000036) (Ici q) source :=
    hi.add (integrable_const _)
  have hw := int_weight ⟨he.mean.1,hz.le⟩ hu
  have hx : ∀ᵐ x ∂source.restrict (Ici q), first (earlyH z (q-z)) (x-z) ≤
      cost g x (S x)+0.000036+weight (earlyH z (q-z)) (x-z)*v :=
    (beyond q).mono fun x hx => first_point hs hr he hz hu hx ha hc ht
  have hk := hj.add (hw.mul_const v)
  have hf : IntegrableOn (fun x => first (earlyH z (q-z)) (x-z)) (Ici q) source := by
    apply hk.mono_nonneg (by unfold first; fun_prop) _ hx
    exact .of_forall fun x => by unfold first; positivity
  have hh := integral_mono_ae hf hk hx
  rw [integral_add' hj (hw.mul_const v),integral_add hi (integrable_const _),integral_mul_const,
    setIntegral_const,smul_eq_mul] at hh
  have heq : (∫ x in Ici q, weight (earlyH z (q-z)) (x-z) ∂source) = 0.38*earlyA z q := by
    unfold earlyA;ring
  have he' : 0.38*earlyA z q*v=0.38*earlyA z q*(earlyH z (q-z)-h)+share S g p q := by
    unfold v;field_simp
  rw [heq,he'] at hh
  rw [Price.exterior,ite_eq_left hz]
  change (∫ x in Ici q, first (earlyH z (q-z)) (x-z) ∂source) -
    0.000036*source.real (Ici q) - debit z p ≤ _
  linarith only [hd,hh]

theorem late (hs : Response S g) (ho : Force.Optimal S g) (hr : Retained S g y p q z)
    (he : Last S g y q z) (hz : 17 ≤ z)
    (hb : Feasible z p q (Short.surv q) (lateH (q-z)) 0 0.21) :
    Price.exterior z q - debit z p ≤
      (∫ x in Ici q, cost g x (S x) ∂source) + share S g p q := by
  obtain ⟨ha,h,hc,hd,ht⟩ := hb
  let v := 0.21*(lateH (q-z)-h+share S g p q/Short.surv q/0.21)
  have hi := ho.finite.integrableOn (s:=Ici q)
  have hj : IntegrableOn (fun x => cost g x (S x)+v) (Ici q) source := hi.add (integrable_const _)
  have hx : ∀ᵐ x ∂source.restrict (Ici q), 0.21*last (lateH (q-z)) (x-z) ≤ cost g x (S x)+v :=
    (beyond q).mono fun x hx => last_point hs hr he hx ha hc ht
  have hf : IntegrableOn (fun x => 0.21*last (lateH (q-z)) (x-z)) (Ici q) source := by
    apply hj.mono_nonneg (by unfold last; fun_prop) _ hx
    exact .of_forall fun x => mul_nonneg (by norm_num) (le_max_right _ _)
  have hh := integral_mono_ae hf hj hx
  rw [integral_add hi (integrable_const _),setIntegral_const,smul_eq_mul,integral_const_mul] at hh
  have heq : Short.surv q*v=0.21*Short.surv q*(lateH (q-z)-h)+share S g p q := by
    unfold v;field_simp
  unfold Short.surv at heq hd
  rw [heq] at hh
  rw [Price.exterior,ite_eq_right hz.not_gt]
  change 0.21*(∫ x in Ici q, last (lateH (q-z)) (x-z) ∂source) - debit z p ≤ _
  linarith only [hd,hh]

structure RayTests : Prop where
  early : ∀ z p q : ℝ, z ∈ Icc 7.30 17 → 2.30 ≤ z-p → q-z ∈ Icc 2.16 4.81 →
    Feasible z p q (earlyA z q) (earlyH z (q-z)) 0.17 0.38
  late : ∀ z p q : ℝ, z ∈ Icc 17 26 → 2.30 ≤ z-p → q-z ∈ Icc 2.16 4.81 →
    Feasible z p q (Short.surv q) (lateH (q-z)) 0 0.21

theorem credit_of_tests (ht : RayTests) {e : Edge} (hs : Response S g) (ho : Force.Optimal S g)
    (hp : Physical e) (hr : Exterior S g y e.q e.s e.w) (he : Last S g y e.s e.w) :
    Price.exterior e.w e.s-e.hinge ≤
      (∫ x in Ici e.s, cost g x (S x) ∂source) + share S g e.q e.s := by
  have h : e.hinge = debit e.w e.q := by rw [Edge.hinge,ite_eq_left he.mean.1];rfl
  rw [h]
  have hu := hp.1.last
  rcases lt_or_ge e.w 17 with hz|hz
  · exact early hs ho hr.toRetained he hz hu
      (ht.early _ _ _ ⟨he.mean.1,hz.le⟩ hp.1.next ⟨hu,hp.2.2⟩)
  exact late hs ho hr.toRetained he hz
    (ht.late _ _ _ ⟨hz,he.mean.2⟩ hp.1.next ⟨hu,hp.2.2⟩)

#print axioms early
#print axioms late
#print axioms credit_of_tests
end AppendixE.Fit.Stop
