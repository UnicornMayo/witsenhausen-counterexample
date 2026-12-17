import Corner
import RayFloorSound
namespace Forest
open SampleNat Project

set_option maxHeartbeats 1200000

/-- At a fixed gap either of two source bounds can be used.
The same four interpolation hints work for both bounds. -/
def Mode (P : Plane) (h : Nat) (t : Terms) :=
  (h = P.h ∧ t = P.t) ∨ (0 < P.low ∧ h = 0 ∧ t = terms (Low P.low))

theorem credit_bound {B : Box} {P : Plane} {k n m x y h : Nat} {t : Terms}
    (test : checkPlane B P = true) (hm : Mode P h t)
    (hk : 72 ≤ k) (hu : k < 160) (kx : B.x ≤ k) (ky : k ≤ B.y)
    (hn : channel n = channel B.l) (hr : channel m = channel B.r)
    (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1)
    (hy0 : P.y0 ≤ y) (hy1 : y ≤ P.y1) :
    P.α*x+P.β*y+offset P k h t ≤ (credit k n m x y:Int) := by
  have hc := range_ok test k kx (by omega)
  simp only [checkFour, call_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hc
  let w := Hints4 (P.start+(k-B.x))
  have hd : testFour B P k w (offset P k h t+65) = true := by
    rcases hm with ⟨rfl,rfl⟩|⟨hl,rfl,rfl⟩
    · exact hc.1
    · exact hc.2.resolve_left (Nat.ne_of_gt hl)
  simp only [testFour, Bool.and_eq_true, decide_eq_true_eq, ← hn, ← hr] at hd
  have he := RayFloor.corners hk hu hx0 hx1 hy0 hy1 hd.1.1.1 hd.1.1.2 hd.1.2 hd.2
  omega

/-- Three linear inequalities per endpoint give two Bellman inequalities
and the threshold for all required tests at once. The slope terms cancel
because the sum of the two position indices is fixed by the gap. -/
theorem linear_bound (P : Plane) (t : Terms) (i j k h x y : Nat)
    (A B C D G : Int) (hs : i+j+k = 960)
    (hl1 : t.L1 ≤ A + P.α*x + t.q1*i)
    (hl2 : t.L2 ≤ A + P.α*x - C + t.q2*i)
    (hl3 : t.L3 ≤ A + P.α*x + t.q3*i)
    (hr2 : t.R2 ≤ B + P.β*y + t.q2*j)
    (hr1 : t.R1 ≤ B + P.β*y - D + t.q1*j)
    (hr3 : t.R3 ≤ B + P.β*y + t.q3*j)
    (hc : P.α*x+P.β*y+offset P k h t ≤ G) :
    max (max C D) (P.req:Int) ≤ A+B-level h * Grid.total + G := by
  have cancel (q : Int) : q*(960-(k:Int)) = q*i+q*j := by
    rw [show 960-(k:Int) = (i:Int)+j by omega,mul_add]
  simp only [offset,add_max,max_le_iff,cancel] at hc
  exact max_le (max_le (by linarith only [hl2,hr2,hc.2.1]) (by linarith only [hl1,hr1,hc.1]))
    (by linarith only [hl3,hr3,hc.2.2])

#print axioms credit_bound
#print axioms linear_bound
end Forest
