import EEndBinary
import EEndModel
import EEndHessian
import EEndJetVerify
import EEndCells0
import EEndCells10
import EEndCells20
import EEndCells30
import EEndCells40
import EEndCells50

/-! The terminal price on all physical edges. The middle range is
covered by 59 adjacent closed mean intervals. The argument after
17 is entirely analytic. -/
noncomputable section
namespace AppendixE.End.Table.Test
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

theorem covers_all : Covers 7300000 17000000 :=
  (contiguous (contiguous (contiguous (contiguous (contiguous (cell (by decide) cert0)
    (contiguous (cell (by decide) cert1)
    (cell (by decide) cert2)))
    (contiguous (contiguous (cell (by decide) cert3)
    (cell (by decide) cert4))
    (contiguous (cell (by decide) cert5)
    (cell (by decide) cert6))))
    (contiguous (contiguous (cell (by decide) cert7)
    (contiguous (cell (by decide) cert8)
    (cell (by decide) cert9)))
    (contiguous (contiguous (cell (by decide) cert10)
    (cell (by decide) cert11))
    (contiguous (cell (by decide) cert12)
    (cell (by decide) cert13)))))
    (contiguous (contiguous (contiguous (cell (by decide) cert14)
    (contiguous (cell (by decide) cert15)
    (cell (by decide) cert16)))
    (contiguous (contiguous (cell (by decide) cert17)
    (cell (by decide) cert18))
    (contiguous (cell (by decide) cert19)
    (cell (by decide) cert20))))
    (contiguous (contiguous (contiguous (cell (by decide) cert21)
    (cell (by decide) cert22))
    (contiguous (cell (by decide) cert23)
    (cell (by decide) cert24)))
    (contiguous (contiguous (cell (by decide) cert25)
    (cell (by decide) cert26))
    (contiguous (cell (by decide) cert27)
    (cell (by decide) cert28))))))
    (contiguous (contiguous (contiguous (contiguous (cell (by decide) cert29)
    (contiguous (cell (by decide) cert30)
    (cell (by decide) cert31)))
    (contiguous (contiguous (cell (by decide) cert32)
    (cell (by decide) cert33))
    (contiguous (cell (by decide) cert34)
    (cell (by decide) cert35))))
    (contiguous (contiguous (contiguous (cell (by decide) cert36)
    (cell (by decide) cert37))
    (contiguous (cell (by decide) cert38)
    (cell (by decide) cert39)))
    (contiguous (contiguous (cell (by decide) cert40)
    (cell (by decide) cert41))
    (contiguous (cell (by decide) cert42)
    (cell (by decide) cert43)))))
    (contiguous (contiguous (contiguous (cell (by decide) cert44)
    (contiguous (cell (by decide) cert45)
    (cell (by decide) cert46)))
    (contiguous (contiguous (cell (by decide) cert47)
    (cell (by decide) cert48))
    (contiguous (cell (by decide) cert49)
    (cell (by decide) cert50))))
    (contiguous (contiguous (contiguous (cell (by decide) cert51)
    (cell (by decide) cert52))
    (contiguous (cell (by decide) cert53)
    (cell (by decide) cert54)))
    (contiguous (contiguous (cell (by decide) cert55)
    (cell (by decide) cert56))
    (contiguous (cell (by decide) cert57)
    (cell (by decide) cert58)))))))

end AppendixE.End.Table.Test

namespace AppendixE.End.Ref

theorem middle_tests (z : ℝ) (hl : 7.30 ≤ z) (hu : z ≤ 17) : Mid.Tests z :=
  Table.Test.covers_all z (by norm_num;linarith) (by norm_num;linarith)

theorem endEstimate : Price.EndEstimate :=
  Mid.terminal_estimate (fun z hl hu => middle_tests z hl hu.le)


/-- The absent-neighbor debit works for every incoming switch in the full
interval. The outgoing estimate below uses the same debit. -/
def terminalFee (z : ℝ) := εBound z (if z < 17 then Mid.fee z else 0.0005)

theorem absent_bound {z p : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 26)
    (hp : z-4.81 ≤ p) (hp' : p ≤ z-1.90) :
    -terminalFee z ≤ residual γ (δ z) p (left z)+0.08*D γ (-p) (right (-z)) := by
  unfold terminalFee
  apply removal_debit hl hu hp
  split_ifs with hm
  · have hs := middle_tests z hl hm.le
    obtain ⟨hA,ha,hb⟩ := Mid.outgoing hl hm (Mid.range hl hm).2.2.1
    exact Mid.debit_le hl hm hp hp' hA ha hb hs.third hs.moment_le
  exact debit17 (le_of_not_gt hm) hu (far_inputs (le_of_not_gt hm) hu).1 hp hp'

/-- The scalar U+I estimate, independent of the choice of a physical edge. -/
theorem bellman_terminal {z x : ℝ} (hl : 7.30 ≤ z) (hu : z ≤ 26)
    (hx : z+2.16 ≤ x) (hx' : x ≤ z+4.81) :
    -1.46/1000000 ≤ terminal z (terminalFee z) (Price.exterior z) x := by
  unfold terminalFee
  split_ifs with hm
  · exact Mid.end_at hl hm (middle_tests z hl hm.le) hx hx'
  have ht := le_of_not_gt hm
  obtain ⟨h,i⟩ := far_inputs ht hu
  have hh := Late.terminal17 ht hu h i hx hx'
  unfold terminal at *
  rw [exterior17 ht hx']
  linarith only [hh]

#print axioms absent_bound
#print axioms bellman_terminal
#print axioms actual_reference
#print axioms reference_continuation
#print axioms AppendixE.End.binary_end
#print axioms AppendixE.End.cut_motion
#print axioms AppendixE.End.cut_motion_hessian
#print axioms AppendixE.End.cut_motion_scalar
#print axioms denominators
#print axioms running_min
#print axioms nominal_bounds
#print axioms middle_tests
#print axioms referenceBounds
#print axioms endEstimate

end AppendixE.End.Ref
