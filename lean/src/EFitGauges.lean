import EFitZones0
import EFitZones1
import EFitZones2
import EFitZones3
import EFitZones4
import EFitBinary

/-! Exact rational corner witnesses for the early terminal policy. -/
noncomputable section
namespace AppendixE.Fit.Gauge
open Real Set Stop
set_option maxHeartbeats 15000000
set_option maxRecDepth 17000

theorem both (z w : ℝ) (hz : z ∈ Icc 7.30 17) (hw : w ∈ Icc 2.16 4.81) :
    Frame.legal false z w ∧ Frame.legal true z w := by
  have hz : z ∈ Icc (((73/10):ℚ):ℝ) ((17:ℚ):ℝ) := by norm_num [mem_Icc] at hz ⊢;exact hz
  have hw : w ∈ Icc (((54/25):ℚ):ℝ) (((481/100):ℚ):ℝ) := by norm_num [mem_Icc] at hw ⊢;exact hw
  constructor
  · rcases _root_.le_total w (((697/200):ℚ):ℝ) with hv|hv
    · have hw : w ∈ Icc (((54/25):ℚ):ℝ) (((697/200):ℚ):ℝ) := ⟨hw.1,hv⟩
      rcases _root_.le_total z (((243/20):ℚ):ℝ) with hv|hv
      · have hz : z ∈ Icc (((73/10):ℚ):ℝ) (((243/20):ℚ):ℝ) := ⟨hz.1,hv⟩
        exact zone0 hz hw
      · have hz : z ∈ Icc (((243/20):ℚ):ℝ) ((17:ℚ):ℝ) := ⟨hv,hz.2⟩
        exact zone1 hz hw
    · have hw : w ∈ Icc (((697/200):ℚ):ℝ) (((481/100):ℚ):ℝ) := ⟨hv,hw.2⟩
      exact zone2 hz hw
  · rcases _root_.le_total w (((697/200):ℚ):ℝ) with hv|hv
    · have hw : w ∈ Icc (((54/25):ℚ):ℝ) (((697/200):ℚ):ℝ) := ⟨hw.1,hv⟩
      rcases _root_.le_total z (((243/20):ℚ):ℝ) with hv|hv
      · have hz : z ∈ Icc (((73/10):ℚ):ℝ) (((243/20):ℚ):ℝ) := ⟨hz.1,hv⟩
        rcases _root_.le_total w (((1129/400):ℚ):ℝ) with hv|hv
        · have hw : w ∈ Icc (((54/25):ℚ):ℝ) (((1129/400):ℚ):ℝ) := ⟨hw.1,hv⟩
          rcases _root_.le_total z (((389/40):ℚ):ℝ) with hv|hv
          · have hz : z ∈ Icc (((73/10):ℚ):ℝ) (((389/40):ℚ):ℝ) := ⟨hz.1,hv⟩
            exact zone3 hz hw
          · have hz : z ∈ Icc (((389/40):ℚ):ℝ) (((243/20):ℚ):ℝ) := ⟨hv,hz.2⟩
            exact zone4 hz hw
        · have hw : w ∈ Icc (((1129/400):ℚ):ℝ) (((697/200):ℚ):ℝ) := ⟨hv,hw.2⟩
          rcases _root_.le_total z (((389/40):ℚ):ℝ) with hv|hv
          · have hz : z ∈ Icc (((73/10):ℚ):ℝ) (((389/40):ℚ):ℝ) := ⟨hz.1,hv⟩
            exact zone5 hz hw
          · have hz : z ∈ Icc (((389/40):ℚ):ℝ) (((243/20):ℚ):ℝ) := ⟨hv,hz.2⟩
            exact zone6 hz hw
      · have hz : z ∈ Icc (((243/20):ℚ):ℝ) ((17:ℚ):ℝ) := ⟨hv,hz.2⟩
        rcases _root_.le_total w (((1129/400):ℚ):ℝ) with hv|hv
        · have hw : w ∈ Icc (((54/25):ℚ):ℝ) (((1129/400):ℚ):ℝ) := ⟨hw.1,hv⟩
          exact zone7 hz hw
        · have hw : w ∈ Icc (((1129/400):ℚ):ℝ) (((697/200):ℚ):ℝ) := ⟨hv,hw.2⟩
          exact zone8 hz hw
    · have hw : w ∈ Icc (((697/200):ℚ):ℝ) (((481/100):ℚ):ℝ) := ⟨hv,hw.2⟩
      rcases _root_.le_total z (((243/20):ℚ):ℝ) with hv|hv
      · have hz : z ∈ Icc (((73/10):ℚ):ℝ) (((243/20):ℚ):ℝ) := ⟨hz.1,hv⟩
        rcases _root_.le_total w (((1659/400):ℚ):ℝ) with hv|hv
        · have hw : w ∈ Icc (((697/200):ℚ):ℝ) (((1659/400):ℚ):ℝ) := ⟨hw.1,hv⟩
          rcases _root_.le_total z (((389/40):ℚ):ℝ) with hv|hv
          · have hz : z ∈ Icc (((73/10):ℚ):ℝ) (((389/40):ℚ):ℝ) := ⟨hz.1,hv⟩
            exact zone9 hz hw
          · have hz : z ∈ Icc (((389/40):ℚ):ℝ) (((243/20):ℚ):ℝ) := ⟨hv,hz.2⟩
            exact zone10 hz hw
        · have hw : w ∈ Icc (((1659/400):ℚ):ℝ) (((481/100):ℚ):ℝ) := ⟨hv,hw.2⟩
          rcases _root_.le_total z (((389/40):ℚ):ℝ) with hv|hv
          · have hz : z ∈ Icc (((73/10):ℚ):ℝ) (((389/40):ℚ):ℝ) := ⟨hz.1,hv⟩
            exact zone11 hz hw
          · have hz : z ∈ Icc (((389/40):ℚ):ℝ) (((243/20):ℚ):ℝ) := ⟨hv,hz.2⟩
            exact zone12 hz hw
      · have hz : z ∈ Icc (((243/20):ℚ):ℝ) ((17:ℚ):ℝ) := ⟨hv,hz.2⟩
        rcases _root_.le_total w (((1659/400):ℚ):ℝ) with hv|hv
        · have hw : w ∈ Icc (((697/200):ℚ):ℝ) (((1659/400):ℚ):ℝ) := ⟨hw.1,hv⟩
          exact zone13 hz hw
        · have hw : w ∈ Icc (((1659/400):ℚ):ℝ) (((481/100):ℚ):ℝ) := ⟨hv,hw.2⟩
          exact zone14 hz hw

theorem early_gauges (z r : ℝ) (hz : z ∈ Icc 7.30 17) (hr : r ∈ Icc 2.16 4.81) :
    Gauges earlyL (earlyA z (z+r)) 6 (earlyH z r) z (z+r) := by
  have hp : 0 < earlyA z (z+r) := by
    rw [a_eq hz hr]
    have := V_pos (u z r) (v z r)
    have := h_pos hz hr
    have := AppendixD.Force.gamma_pos (z+r)
    unfold γ;positivity
  exact ⟨hp,(both z r hz hr).1,(both z r hz hr).2⟩

theorem mass_tests : MassTests := ⟨early_gauges,late_gauges⟩

theorem tail_credit : Fold.TailCredit := Stop.tail_credit GT.binary_tests mass_tests

#print axioms early_gauges
#print axioms mass_tests
#print axioms tail_credit
end AppendixE.Fit.Gauge
