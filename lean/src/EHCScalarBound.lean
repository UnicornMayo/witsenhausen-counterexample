import EHCScalar
import EHCModel

/-! A list of exact scalar argument and enclosure pairs. -/
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000


def accepted (p : ℤ × R) := decide (|p.1| ≤ 128*D) && (scalar p.1).subset p.2

theorem accepted_exp {p : ℤ × R} (h : accepted p=true) : Hit p.2 (Real.exp (val p.1)) := by
  have ht := Bool.and_eq_true_iff.mp h
  exact (scalar_hit (of_decide_eq_true ht.1)).weaken ht.2

theorem accepted_ball {p : ℤ × R} (h : accepted p=true) {S : ℤ} (hs : 0 < S) (x y : ℝ) :
    Fit.Ball.Holds S [[p.2.midpoint S]] (p.2.radius S) x y (Real.exp (val p.1)) :=
  (accepted_exp h).scalar hs x y

#print axioms accepted_ball
end AppendixE.Series.Numeric
