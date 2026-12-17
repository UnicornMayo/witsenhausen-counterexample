import XMidGaussian
import XRouted

/-! Recover the concrete weighted comparison using the general midpoint
law, and connect it to the kernel-checked retained groups. -/
noncomputable section
namespace WitsExt
open MeasureTheory AppendixA AppendixB AppendixD AppendixABCD AppendixE
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

theorem benchmark_total_diff (l : List Edge) :
    0.068 * total Edge.diff l ≤ (1+5/106)^2 * total Edge.square l := by
  induction l with
  | nil => simp
  | cons e _ ih =>
    have h := pow_le_pow_left₀ (abs_nonneg _) (benchmark_comparison e.z e.d) 2
    rw [sq_abs,mul_pow,sq_abs] at h
    rw [total_cons,total_cons]
    have he : 0.068 * e.diff ≤ (1+5/106)^2 * e.square := by
      unfold Edge.diff Edge.square Edge.mid
      linarith only [mul_le_mul_of_nonneg_left h e.weight.le]
    linarith only [he,ih]

theorem benchmark_rms {l : List Edge} (hw : 0.138 < total Edge.density l)
    (hj : total Edge.square l ≤ 0.16692231009566-0.1669091) :
    Real.sqrt (total Edge.diff l / total Edge.density l) < 0.040 := by
  have hw' : 0 < total Edge.density l := by linarith only [hw]
  have hn : 0 ≤ total Edge.diff l := total_nonneg fun e _ =>
    mul_nonneg e.weight.le (sq_nonneg _)
  rw [Real.sqrt_lt (div_nonneg hn hw'.le) (by norm_num),div_lt_iff₀ hw']
  linarith only [benchmark_total_diff l,hw,hj]

/-- The displayed RMS conclusion, for every minimizing pair under
the paper's feasible comparison. The input is a cost bound on a
measurable competitor, with no bound assumed on the minimizer. -/
theorem cor_mid_rms {S g A f : ℝ → ℝ}
    (hs : Measurable S) (hg : Measurable g) (ho : Minimizes S g)
    (ha : Measurable A) (hf : Measurable f)
    (hu : J A f < ENNReal.ofReal 0.166922310095540648) :
    ENNReal.ofReal 0.1669091 ≤ J S g ∧
    (∃ m, NearestZero (receiver S) m) ∧
    ∃ T, RegularVersion S T (receiver S) ∧ ∀ m, NearestZero (receiver S) m →
      ∃ p q z l r, Observed T (receiver S) m p q z l r ∧
        Price.Conclusions S p q z l r ∧
        Real.sqrt (total (fun e => e.density * (e.d - benchmark.ref e.mid)^2) (l++r) /
          total Edge.density (l++r)) < 0.040 := by
  have hb : J A f ≤ ENNReal.ofReal 0.16692231009566 :=
    hu.le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨he,hl,hn,T,hv,hm⟩ := WitsRechecked.AppendixABCDE.stability hs hg ho ha hf hb
  refine ⟨hl.trans_eq he,hn,T,hv,fun m h => ?_⟩
  obtain ⟨p,q,z,l,r,hr,hc⟩ := hm m h
  refine ⟨p,q,z,l,r,hr,hc,?_⟩
  rw [benchmark_ref]
  exact hc.rms

#print axioms benchmark_total_diff
#print axioms benchmark_rms
#print axioms cor_mid_rms
end WitsExt
