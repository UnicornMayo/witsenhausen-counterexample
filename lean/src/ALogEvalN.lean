import ALogMoments

/-! Expand the negative trial and evaluate each exponential moment. -/
noncomputable section
namespace AppendixA.LogIntegral
open Real MeasureTheory Set
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def Nn (a : ℝ) := 51131406829/220114125+366177103/1334025*a+929443/10560*a^2

theorem eval_n (a : ℝ) :
    Eval (fun t => major a (mn a) (Cn a t) (Pn t) t) (Nn a) := by
  have h := (Eval.add
      (Eval.add
      (Eval.add
      (Eval.add
      (monomial 2 0 (by decide) (1073/5+6001/20*a+144*a^2))
      (monomial 3 0 (by decide) (-112/5+20*a)))
      (Eval.add
      (monomial 4 0 (by decide) (64/5+16/5*a))
      (monomial 6 0 (by decide) (-1771/20*a-11753/32*a^2))))
      (Eval.add
      (Eval.add
      (monomial 6 1 (by decide) (506/5+1679/4*a))
      (monomial 7 0 (by decide) (-812/5*a+175/2*a^2)))
      (Eval.add
      (monomial 7 1 (by decide) (928/5-100*a))
      (Eval.add
      (monomial 8 0 (by decide) (336/5*a+14*a^2))
      (monomial 8 1 (by decide) (-384/5-16*a))))))
      (Eval.add
      (Eval.add
      (Eval.add
      (monomial 10 0 (by decide) (25921/64*a^2))
      (monomial 10 1 (by decide) (-3703/4*a)))
      (Eval.add
      (monomial 10 2 (by decide) (529))
      (monomial 11 0 (by decide) (-1127/4*a^2))))
      (Eval.add
      (Eval.add
      (monomial 11 1 (by decide) (644*a))
      (monomial 11 2 (by decide) (-368)))
      (Eval.add
      (monomial 12 0 (by decide) (49*a^2))
      (Eval.add
      (monomial 12 1 (by decide) (-112*a))
      (monomial 12 2 (by decide) (64)))))))
  convert h using 1
  · funext t
    unfold major Cn mn Pn w d D
    ring
  · norm_num [Nn,Nat.factorial]
    ring

#print axioms eval_n
end AppendixA.LogIntegral
