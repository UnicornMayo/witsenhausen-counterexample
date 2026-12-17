import MRegretGeneral
import MRegretRefit
import MRegretResponse
import MRegretGauss
import MRegretBranch

/-! Refitting plus the regret of the original action relative to any
best response. The chosen pair attaining the global minimum is separate
from the low-cost law whose crossing probabilities are estimated. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory Real AppendixA AppendixABCD AppendixD AppendixD.Force
set_option maxHeartbeats 2600000

def refitLoss (P : Measure (ℝ × ℝ)) (g : ℝ → ℝ) :=
  ∫ y, Bayes.den (P.map Prod.snd) id y * (g y - jointReceiver P y)^2

def charge (P : Measure (ℝ × ℝ)) (S : ℝ → ℝ) :=
  regret P Prod.fst Prod.snd (1/25) (risk (jointReceiver P)) S

variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
  {S g U k : ℝ → ℝ} {n : ℕ} {L : Fin n → Jump}

theorem refitLoss_nonneg (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (g : ℝ → ℝ) :
    0 ≤ refitLoss P g := by
  have : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  exact integral_nonneg (fun y => mul_nonneg (Bayes.den_pos measurable_id y).le (sq_nonneg _))

theorem benchmark_bounds (hx : P.map Prod.fst = Bayes.source)
    (hf : jointJ P (jointReceiver P) < ⊤)
    (hs : ∀ x, Minimum (jointReceiver P) x (S x)) (hl : CentralJumps S (jointReceiver P) L) :
    Bounds P Prod.fst Prod.snd L (1/25) (gamma 0) 0.194 (charge P S) := by
  have : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hg : Estimator (jointReceiver P) := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
  have hh : Density P Prod.fst gamma :=
    ⟨measurable_fst,gamma_meas,fun x => (gamma_pos x).le,hx.trans gamma_density⟩
  have hi : Integrable (fun p => p.1) P := by
    have hk : Integrable (fun t : ℝ => t) (P.map Prod.fst) := hx.symm ▸ state_int
    exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hk
  have he (x v : ℝ) :
      cost (1/25) (risk (jointReceiver P)) x v = AppendixA.cost (jointReceiver P) x v := by
    unfold cost AppendixA.cost
    ring
  have hb (x v : ℝ) : cost (1/25) (risk (jointReceiver P)) x (S x) ≤
      cost (1/25) (risk (jointReceiver P)) x v := by
    rw [he,he]
    exact hs x v
  have hn : Fintype.card (Fin n) ≤ 4 := by rw [Fintype.card_fin]; have := hl.count; omega
  have hp (i j : Fin n) (hij : i ≠ j) : 5 ≤ |(L i).x-(L j).x| := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm]
      exact (hl.sep i j h).le.trans (le_abs_self _)
    exact (hl.sep j i h).le.trans (le_abs_self _)
  exact bound L (by norm_num) hl.valid hl.inj hb hh measurable_snd hi (response_cost hx hg hf hs).2.2.1
    (gamma_pos _) (ae_of_all _ gamma_peak) (by norm_num) (ae_of_all _ (gamma_shifted L hn hp))

theorem benchmark_budget (hx : P.map Prod.fst = Bayes.source)
    (hg : Measurable g) (hb : jointJ P g ≤ ENNReal.ofReal 0.16692231009566)
    (hs : ∀ x, Minimum (jointReceiver P) x (S x))
    (hu : Measurable U) (hk : Measurable k) (ho : Minimizes U k) :
    refitLoss P g + charge P S ≤ (jointJ P g).toReal - (J U k).toReal ∧
    (jointJ P g).toReal - (J U k).toReal < 0.000013211 := by
  have hf := lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  have : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have he : Estimator (jointReceiver P) := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
  obtain ⟨hr,_,hr'⟩ := joint_refit P hg hf
  obtain ⟨hm,hc,_,hc'⟩ := response_cost hx he (hr.trans_lt hf) hs
  have hmin := ho S (jointReceiver P) hm he.measurable
  have h₁ := hc.trans_lt (hr.trans_lt hf)
  have h₂ := ENNReal.toReal_mono h₁.ne hmin
  have h₃ := ENNReal.toReal_mono (hmin.trans_lt h₁).ne (AppendixABCDE.minimizer_lower hu hk ho)
  have h₄ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by norm_num)] at h₃ h₄
  change (jointJ P g).toReal = (jointJ P (jointReceiver P)).toReal + refitLoss P g at hr'
  change charge P S = _ at hc'
  constructor <;> linarith only [h₂,h₃,h₄,hr',hc']

#print axioms benchmark_bounds
#print axioms benchmark_budget
end MainPaper.Cross
