import EFitShift
import EDiscard

/-! Two purely scalar tests. The two Gaussian masses need checking at
only two values of the inward radius. -/
noncomputable section
namespace AppendixE.Fit.Stop
open Real MeasureTheory Set AppendixA AppendixD AppendixD.Bayes
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600

structure BinaryTests : Prop where
  early : ScalarTest earlyL 6 7.43 0.17 0.38
  late : ScalarTest lateL 7.241 8.024 0 0.21

def Gauges (L : ℝ → ℝ) (a l H z q : ℝ) :=
  0 < a ∧ a*needed L l ≤ mass (z-2.30) q ∧ a*needed L H ≤ mass (z-3.18) q

structure MassTests : Prop where
  early : ∀ z r : ℝ, z ∈ Icc 7.30 17 → r ∈ Icc 2.16 4.81 →
    Gauges earlyL (earlyA z (z+r)) 6 (earlyH z r) z (z+r)
  late : ∀ z r : ℝ, z ∈ Icc 17 26 → r ∈ Icc 2.16 4.81 →
    Gauges lateL (Short.surv (z+r)) 7.241 (lateH r) z (z+r)

theorem early_range {z r : ℝ} (hz : z ∈ Icc 7.30 17) (hr : r ∈ Icc 2.16 4.81) :
    earlyH z r ∈ Icc 6.13 7.43 := by
  have he := mul_le_mul hz.1 hr.1 (by norm_num) (by linarith only [hz.1])
  have hf := mul_le_mul hz.2 hr.2 (by linarith only [hr.1]) (by norm_num)
  unfold earlyH
  constructor <;> linarith only [hz.1,hz.2,hr.1,hr.2,he,hf]

theorem late_range {r : ℝ} (hr : r ∈ Icc 2.16 4.81) :
    lateH r ∈ Icc 7.38 8.024 := by
  unfold lateH;constructor <;> linarith only [hr.1,hr.2]

theorem tests (hb : BinaryTests) (hm : MassTests) : RayTests := by
  constructor
  · intro z p q hz hp hr
    have ht := hm.early z _ hz hr
    rw [add_sub_cancel] at ht
    obtain ⟨ha,h₀,h₁⟩ := ht
    have hh := early_range hz hr
    apply transfer earlyL_convex hb.early (by norm_num) ha ⟨by linarith [hh.1],hh.2⟩
      _ h₁ (early_anchor hh.1)
    exact h₀.trans (sub_le_sub_left (stateLaw.strict.monotone (by linarith : p ≤ z-2.30)) _)
  intro z p q hz hp hr
  have ht := hm.late z _ hz hr
  rw [add_sub_cancel] at ht
  obtain ⟨ha,h₀,h₁⟩ := ht
  have hh := late_range hr
  apply transfer lateL_convex hb.late (by norm_num) ha ⟨by linarith [hh.1],hh.2⟩
    _ h₁ (late_anchor hh.1)
  exact h₀.trans (sub_le_sub_left (stateLaw.strict.monotone (by linarith : p ≤ z-2.30)) _)

theorem tail_credit (hb : BinaryTests) (hm : MassTests) : Fold.TailCredit :=
  fun _ _ _ _ hs ho hp hr he => credit_of_tests (tests hb hm) hs ho hp hr he

#print axioms tail_credit
end AppendixE.Fit.Stop
