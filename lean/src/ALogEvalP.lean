import ALogMoments

/-! Expand the positive trial and evaluate each exponential moment. -/
noncomputable section
namespace AppendixA.LogIntegral
open Real MeasureTheory Set
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def Np (a : ℝ) := 107807971/582120+25601361/86240*a+19963817/147840*a^2

theorem eval_p (a : ℝ) :
    Eval (fun t => major a (mp a) (Cp a t) (Pp t) t) (Np a) := by
  have h := (Eval.add
      (Eval.add
      (Eval.add
      (Eval.add
      (monomial 2 0 (by decide) (1536/5+2098/5*a+144*a^2))
      (monomial 2 1 (by decide) (-336/5-89/2*a)))
      (Eval.add
      (monomial 2 2 (by decide) (4))
      (monomial 3 0 (by decide) (2176/5+1394/5*a))))
      (Eval.add
      (Eval.add
      (monomial 3 1 (by decide) (-2992/5-697/2*a))
      (monomial 3 2 (by decide) (68)))
      (Eval.add
      (monomial 4 0 (by decide) (-2023/10*a))
      (Eval.add
      (monomial 4 1 (by decide) (-1156/5+2023/8*a))
      (monomial 4 2 (by decide) (289))))))
      (Eval.add
      (Eval.add
      (Eval.add
      (monomial 6 0 (by decide) (-336/5-613/10*a-89/8*a^2))
      (monomial 6 1 (by decide) (8+2*a)))
      (Eval.add
      (monomial 7 0 (by decide) (-2992/5-4981/10*a-697/8*a^2))
      (monomial 7 1 (by decide) (136+34*a))))
      (Eval.add
      (Eval.add
      (monomial 8 0 (by decide) (-1156/5+7803/40*a+2023/32*a^2))
      (monomial 8 1 (by decide) (578+289/2*a)))
      (Eval.add
      (monomial 10 0 (by decide) (4+2*a+1/4*a^2))
      (Eval.add
      (monomial 11 0 (by decide) (68+34*a+17/4*a^2))
      (monomial 12 0 (by decide) (289+289/2*a+289/16*a^2)))))))
  convert h using 1
  · funext t
    unfold major Cp mp Pp w d D
    ring
  · norm_num [Np,Nat.factorial]
    ring

#print axioms eval_p
end AppendixA.LogIntegral
