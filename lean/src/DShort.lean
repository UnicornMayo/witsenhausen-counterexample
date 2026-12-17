import DShortTests
import DBinary
import DReflect

/-! The short-or-distant alternative for arbitrary minimizing actions.
The comparison includes isolated ties. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB MeasureTheory
set_option maxHeartbeats 1500000
variable {g : ℝ → ℝ} {m s x w : ℝ}

/-- The derivative bounds exclude all displacements from 0.59 to 1.50. -/
theorem medium_excluded (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (hl : 0.59 ≤ s-m) (hu : s-m ≤ 1.5)
    (hx : x-m ≤ 4.4 ∨ ∃ w, 3.6 < w-m ∧ w-m ≤ 8.06 ∧ risk g w ≤ 0.17) : False := by
  have hv := risk_above hg hm hp hl (by linarith)
  have hc := (test_both hg hp hs (by linarith) (by linarith) hx).imp_right
    (fun h => And.intro (by linarith : 17/100 ≤ risk g s) h)
  rcases le_total (s-m) (11/10) with h|h
  · have hd := translated_data hg hm (s-m)
    rw [add_sub_cancel] at hd
    exact Contact.middle_excluded (by linarith) h (by linarith) hd hc
  have hcurv := translated_curvature hg (m+11/10) (s-m-11/10)
    (c:=62/100) (l:=2) (fun v => by linarith only [curvature_two hg v])
  refine Contact.long_excluded (by linarith) (by linarith) hcurv ?_ ?_
  · simp only [add_zero]
    have he := risk_derivative_endpoint hg hm hp
    rw [show (1.10:ℝ)=11/10 by norm_num] at he
    linarith
  · rw [show 11/10+(s-m-11/10) = s-m by ring,
      show m+11/10+(s-m-11/10) = s by ring]
    exact hc

theorem minimizer_upper (hg : Estimator g) (hp : risk g m ≤ 0.17)
    (hs : Minimum g x s) (ht : m ≤ s) (hu : s-m ≤ 3.0225)
    (hx : x-m ≤ 4.4 ∨ ∃ w, 3.6 < w-m ∧ w-m ≤ 8.06 ∧ risk g w ≤ 0.17) :
    risk g s ≤ 0.17+0.04*(s-m)*(8.80-(s-m)) := by
  rcases test_both hg hp hs ht hu hx with h|⟨d,hd,_,hv,_⟩
  · linarith only [h.1]
  linarith only [hv,mul_le_mul_of_nonneg_left (show d ≤ 8.8 by linarith) (sub_nonneg.mpr ht)]

theorem gap_excluded (hg : Estimator g) (hp : risk g m ≤ 0.17)
    (hs : Minimum g x s) (hl : 1.5 ≤ s-m) (hu : s-m ≤ 3.0225)
    (hx : x-m ≤ 4.4 ∨ ∃ w, 3.6 < w-m ∧ w-m ≤ 8.06 ∧ risk g w ≤ 0.17) : False := by
  have h := abs_of_nonneg (show 0 ≤ s-m by linarith)
  have hb := binary_short (t:=s-m) (by rwa [h]) (by rwa [h])
  rw [h] at hb
  have hr := pair_le_weighted hg (w:=fun _ => 9/4) (fun _ => by norm_num)
    measurable_const (z:=m) ((hg.int_risk m).const_mul (9/4)) s
  rw [integral_const_mul,← risk] at hr
  linarith only [hb,hr,hp,minimizer_upper hg hp hs (by linarith) hu hx]

theorem dichotomy (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (ht : m ≤ s)
    (hx : x-m ≤ 4.4 ∨ ∃ w, 3.6 < w-m ∧ w-m ≤ 8.06 ∧ risk g w ≤ 0.17) :
    (s-m < 0.59 ∧ risk g s < 0.30 ∧ s-m ≤ 0.133*(x-m) ∧
      (risk g m ≤ 0.11 → s-m ≤ 0.098*(x-m))) ∨ 3.0225 < s-m := by
  rcases lt_or_ge 3.0225 (s-m) with h|h
  · exact .inr h
  have hu : s-m < 0.59 := by
    by_contra! hl
    rcases le_total (s-m) 1.5 with h'|h'
    · exact medium_excluded hg hm hp hs hl h' hx
    exact gap_excluded hg hp hs h' h hx
  exact .inl ⟨hu,short_low hg hp hs ht hu.le hx,displacement hg hm hp hs ht hu.le⟩

theorem distant_excluded (hg : Estimator g) (hp : risk g m ≤ 0.17)
    (hs : Minimum g x s) (hx : x-m ≤ 2.2) : s-m < 3.0225 := by
  by_contra! h
  have ht : 0 ≤ s-m := by linarith
  have he := abs_of_nonneg ht
  have hb := (binary_distant (t:=s-m) (by rwa [he])).trans_le (pair_le_risk hg m s)
  rw [he] at hb
  linarith only [hb,hp,test_center hp hs,mul_le_mul_of_nonneg_left hx ht]

theorem nearby (hg : Estimator g) (hm : AppendixA.slope g m = 0)
    (hp : risk g m ≤ 0.17) (hs : Minimum g x s) (ht : m ≤ s) (hx : x-m ≤ 2.2) :
    s-m < 0.59 ∧ risk g s < 0.30 ∧ s-m ≤ 0.133*(x-m) ∧
      (risk g m ≤ 0.11 → s-m ≤ 0.098*(x-m)) :=
  (dichotomy hg hm hp hs ht (.inl (by linarith))).resolve_right
    (not_lt.mpr (distant_excluded hg hp hs hx).le)

#print axioms medium_excluded
#print axioms gap_excluded
#print axioms dichotomy
#print axioms nearby
end AppendixD
