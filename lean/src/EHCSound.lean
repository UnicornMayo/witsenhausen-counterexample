import EHCWeights
import ESeriesHeat

/-! Full directed enclosure for each entry of the real heat center. -/
noncomputable section
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open R Thermal AppendixA

namespace Arg
variable {a : Arg}

theorem Good.main (h : a.Good) (n : ℕ) :
    Hit (a.main n) (correction (val a.d) (val a.l/val a.d) n 15) := by
  rw [correction,Finset.mul_sum]
  apply Hit.sum
  intro i hi
  have hc := (((sec_hit i hi).sub (whole (4^(i+1)))).mul (h.inv.pow (2*i))).mul
    (h.hermite (2*i+n))
  push_cast at hc
  convert hc using 1 <;> try rfl
  rw [ψ,div_pow (1:ℝ),one_pow]
  ring

theorem Good.err (h : a.Good) (n : ℕ) : Hit (a.err n) (radius (val a.d) n 30) := by
  have h₂ : Hit ((z 2).div 3) ((2:ℝ)/3) := by
    simpa using (whole 2).div (show 0 < 3 by decide)
  have hh := ((((whole 2).mul phi_hit).mul (h₂.pow 31)).mul (h.inv.pow 30)).mul (absM_hit (30+n))
  simp only [Nat.cast_ofNat,div_pow (1:ℝ),one_pow,←div_eq_mul_one_div] at hh
  exact hh

theorem Good.center (h : a.Good) (n : ℕ) :
    Hit (a.answer n) (Series.center (val a.d) (val a.l) n) := by
  have hm := ((h.main n).add (h.flanks one.neg (by norm_num) n)).add
    (h.flanks one (by norm_num) n)
  exact hm.widen (h.err n) (center_bound h.pos _ n 15 (by decide))

def Verified (a : Arg) (t : List R) :=
  0 < val a.d ∧ ∀ n < 82, Hit (t[n]?.getD (z 0)) (Series.center (val a.d) (val a.l) n)

theorem verified (h : a.Good) {t : List R} (ht : a.covers t=true) : a.Verified t := by
  exact ⟨h.pos,fun n hn => (h.center n).weaken (List.all_eq_true.mp ht _ (List.mem_range.mpr hn))⟩

#print axioms verified
end Arg
end AppendixE.Series.Numeric
