import MRegretBase
import ESpaceBook

/-! The averaged site spacings of Appendix C imply bounds for all
consecutive risk centers meeting the two windows. The cost hypothesis
uses the joint law of state and action and does not require optimality. -/
noncomputable section
namespace MainPaper.Cross
open AppendixA AppendixB AppendixC.Source AppendixD AppendixABCD MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 1800000

def SharpGap (g : ℝ → ℝ) :=
  ∀ m n, Consecutive g m n → m ≤ 7.50 → -7.50 ≤ n →
    6.156-7.50/76 < n-m ∧ (m ≤ 3.50 → -3.50 ≤ n → 6.341-3.50/76 < n-m)

private theorem undo {m n u v h d : ℝ} {i j : ℤ} (hu : Passing.Point m u i)
    (hv : Passing.Point n v j) (hc : m < n)
    (hh : 0 ≤ h) (hl : m ≤ h) (hr : -h ≤ n) (hd : d < v-u) : d-h/76 < n-m := by
  rcases le_total 0 m with h₁|h₁
  · linarith [(hu.pos h₁).2.2,(hv.pos (h₁.trans hc.le)).2.1]
  rcases le_total 0 n with h₂|h₂
  · linarith [(hu.flip.pos (neg_nonneg.mpr h₁)).2.1,(hv.pos h₂).2.1]
  linarith [(hu.flip.pos (neg_nonneg.mpr h₁)).2.1,(hv.flip.pos (neg_nonneg.mpr h₂)).2.2]

theorem sharp_gap {g : ℝ → ℝ} (hg : Estimator g)
    (hb : restrictedValue g ≤ 0.16692231009566) : SharpGap g := by
  rcases AppendixABC.alternatives hg with he|⟨n,Z,B,_,hz,hr,hc,hi⟩
  · linarith
  have hbudget := hi.trans hb
  obtain ⟨o,_,ho⟩ := hc.existsPass (hbudget.trans_lt (by norm_num))
  obtain ⟨m,hm⟩ := Passing.centers hg hz
  have hd := Passing.draw_all hm hr o ho
  obtain ⟨ha,hb'⟩ := Passing.endpoints hm hd
  intro x y hp hx hy
  obtain ⟨i,j,hij,rfl,rfl⟩ := hm.edge ha hb' x y hp hx hy
  have hl := Passing.point (hm.site i) (hd.near i)
  have hu := Passing.point (hm.site j) (hd.near j)
  have he : (i,j) ∈ B.edges := by rw [hr.1]; exact OrderedList.mem_edges.mpr hij
  have h₁ := hc.outer hbudget (i,j) he
  have h₂ := hc.inner hbudget (i,j) he
  dsimp only at h₁ h₂
  rw [hr.2.1 i,hr.2.1 j] at h₁ h₂
  refine ⟨undo hl hu hp.ordered (by norm_num) hx hy
    (h₁ (le_trans hl.inward.2 (max_le hx (by norm_num)))
        (le_trans (le_min hy (by norm_num)) hu.inward.1)).1,?_⟩
  intro ha hb
  exact undo hl hu hp.ordered (by norm_num) ha hb
    (h₂ (le_trans hl.inward.2 (max_le (by linarith) (by norm_num)))
        (le_trans (le_min (by linarith) (by norm_num)) hu.inward.1)).1

theorem joint_sharp_gap {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hx : P.map Prod.fst = Bayes.source)
    (hb : jointJ P (jointReceiver P) ≤ ENNReal.ofReal 0.16692231009566) :
    SharpGap (jointReceiver P) := by
  let : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hg : Estimator (jointReceiver P) := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
  have hh := hg.measurable
  have hm : Measurable (raw (jointReceiver P)) := by unfold raw; fun_prop
  have hn (p) : 0 ≤ raw (jointReceiver P) p := by unfold raw; positivity
  have hi : Integrable (raw (jointReceiver P)) (P.prod Bayes.noise) :=
    ⟨hm.aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mpr
       (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  unfold jointJ at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at hb
  have hj := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 0.16692231009566)).mp hb
  exact sharp_gap hg ((independent_bound hg hx (fun _ => rfl) hi).trans hj)

#print axioms sharp_gap
#print axioms joint_sharp_gap
end MainPaper.Cross
