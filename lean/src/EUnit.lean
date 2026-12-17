import EPhysicalPrice
import ERelaxTrace0
import ERelaxTrace1
import ERelaxTrace2

/-! A weaker, one-sided error allowance for all three price models.
The tolerance is rounded down in units of the common dyadic scale. -/
noncomputable section
namespace AppendixE
open AppendixA AppendixB AppendixD AppendixABCD MeasureTheory Price
set_option maxHeartbeats 2800000

def tolerance : ℝ := (495176015714152109959:ℝ)/Exact.S

theorem tolerance_bound : 0.00000039999999999 < tolerance ∧ tolerance < 0.0000004 := by
  norm_num [tolerance,Exact.S]

theorem polynomial_margin (f : Face) (e : Edge) (hf : f.Valid e) (he : Admissible e) :
    tolerance + sigma e.z + mu e.z * (e.d - Ref.delta e.z)^2 <
        (Exact.raw f).val (f.X e.z) e.Y := by
  cases f with
  | inner => simpa only [tolerance,Exact.Loose.err0,Nat.cast_ofNat] using!
      Exact.Loose.certificate0 hf he
  | outer => simpa only [tolerance,Exact.Loose.err1,Nat.cast_ofNat] using!
      Exact.Loose.certificate1 hf he
  | terminal => simpa only [tolerance,Exact.Loose.err2,Nat.cast_ofNat] using!
      Exact.Loose.certificate2 hf he

def GaussianComparison := Fit.Compare.UnitTest tolerance

theorem pair_test (h : GaussianComparison) : Price.PairTest :=
  Fit.Compare.physical h polynomial_margin

variable {S U g : ℝ → ℝ}

theorem lower (h : GaussianComparison) (hs : Measurable S) (ho : Minimizes S (receiver S)) :
    ENNReal.ofReal 0.1669091 ≤ J S (receiver S) := lower_of_test (pair_test h) hs ho

theorem stability_of_feasible (h : GaussianComparison)
    (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hu : Measurable U) (hg : Measurable g)
    (hb : J U g ≤ ENNReal.ofReal 0.16692231009566) : Price.Result S :=
  feasible_of_test (pair_test h) hs ho hu hg hb

#print axioms polynomial_margin
#print axioms pair_test
#print axioms lower
#print axioms stability_of_feasible
end AppendixE
