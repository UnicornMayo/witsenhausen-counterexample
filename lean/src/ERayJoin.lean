import ERayIntegrals

/-! The split of the piecewise control prediction at the central
switch, and the cancellation of the two exterior masses. -/
noncomputable section
namespace AppendixE.Fold
open Set MeasureTheory AppendixD Fit Price
set_option maxHeartbeats 2700000

variable {S : ℝ → ℝ} {e a : Edge} {t u : List Edge}

theorem all_intervals (hs : Monotone S) (l r : List Edge) (p q : ℝ) :
    IntegrableOn (fun x => (locals l r x).paid x (S x)) (Icc p q) Bayes.source := by
  cases l with
  | nil => exact integrable_local _ hs _ _
  | cons e t =>
    cases r with
    | nil => exact integrable_local _ hs _ _
    | cons a u =>
      have hl := scan_int hs u (backward a) a.w p q
        (fun x => -x) measurable_neg flip
      have hr := scan_int hs (e::t) (neg (forward a)) e.z p q
        id measurable_id id
      unfold IntegrableOn at hl hr
      have he := Integrable.piecewise (s:=Iio e.p) measurableSet_Iio hl.integrableOn hr.integrableOn
      unfold IntegrableOn
      have heq : (fun x => (locals (e::t) (a::u) x).paid x (S x)) = (Iio e.p).piecewise
          (fun x => (flip (scan (-x) u a.w (backward a))).paid x (S x))
          (fun x => (scan x (e::t) e.z (neg (forward a))).paid x (S x)) := by
        funext x
        simp only [Set.piecewise,mem_Iio,locals]
        split <;> rfl
      rw [heq]
      exact he

theorem split (hs : Monotone S) (e a : Edge) (t u : List Edge)
    (h : -e.p < endpoint u a.s) (hp : e.p ≤ e.q) (hq : e.q ≤ endpoint t e.s) :
    controlSavings S (locals (e::t) (a::u)) (retained e.p e.q (e::t) (a::u)) =
      paidRun (reflect S) (-e.p) (endpoint u a.s) a.w u (backward a) +
      (paidPart S e.p e.q (localGroup e.z (neg (forward a)) (forward e)) +
        paidRun S e.q (endpoint t e.s) e.w t (backward e)) := by
  rw [← paid_split hs e t (neg (forward a)) hp hq]
  have hl : -endpoint u a.s ≤ e.p := by linarith
  change part (-endpoint u a.s) (endpoint t e.s)
    (fun x => (locals (e::t) (a::u) x).paid x (S x)) = _
  rw [← join hl (hp.trans hq) (all_intervals hs _ _)]
  apply congrArg₂ (· + ·)
  · have hh := reflect_part (-e.p) (endpoint u a.s) h
      (fun x => (locals (e::t) (a::u) x).paid x (S x))
    rw [neg_neg] at hh
    rw [hh]
    apply same
    intro x hx
    have ht : -x < e.p := by linarith [hx.1]
    simp only [locals,ite_eq_left ht,flip_paid,neg_neg,reflect]
  apply same
  intro x hx
  simp only [locals,ite_eq_right hx.1.not_gt]

theorem surv_eq (x : ℝ) : Short.surv x = 1-G x := by
  have ha : Bayes.source ≪ volume := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num)
  unfold Short.surv G
  rw [←probReal_compl_eq_one_sub measurableSet_Iic,compl_Iic]
  exact (measureReal_congr (Ioi_ae_eq_Ici.filter_mono ha.ae_le)).symm

local instance : Bayes.source.IsNegInvariant := ⟨mirror_source.map_eq⟩
theorem negG (x : ℝ) : G (-x) = Short.surv x := by
  have h (s : Set ℝ) : Bayes.source.real s = ∫ _ in s, (1:ℝ) ∂Bayes.source := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [G,Short.surv,h,h,←integral_indicator measurableSet_Iic,←integral_indicator measurableSet_Ici,
    ← integral_neg_eq_self ((Iic (-x)).indicator _) Bayes.source]
  exact integral_congr_ae (.of_forall fun y => by simp [Set.indicator])

theorem masses (p q a b : ℝ) :
    mass p q + mass q b + mass (-p) a + Short.surv a + Short.surv b = 1 := by
  simp only [mass,negG,surv_eq];ring

#print axioms split
#print axioms masses
end AppendixE.Fold
