import ProjectSIMD

/-! The leaf hints store both slope and intercept as signed values plus
2^60. Subtracting the slope contribution in that representation allows
the kernel to evaluate the entire comparison in natural numbers. -/
namespace Project

def rawIntercept (L q i : Nat) : Nat :=
  Nat.sub (Nat.add L (Nat.mul 1152921504606846976 i)) (Nat.mul q i)

def rawRow (n0 n1 h x0 x1 A q1 q2 q3 L1 L2 L3 i : Nat) :=
  let U := max (rawIntercept L1 q1 i) (rawIntercept L3 q3 i)
  let V := rawIntercept L2 q2 i
  let M := mask n0 n1
  Nat.ble U 4611686018427387903 &&
  Nat.ble V 4611686018427387903 &&
  Nat.beq (Nat.land (rowMask (weights i) (demands i) (cache i h) A x0 x1 U V) M) M

def rawEnd (a b n0 n1 h x0 x1 A q1 q2 q3 L1 L2 L3 : Nat) :=
  Nat.ble b 960 && Nat.ble n1 37 && Nat.ble h 27 &&
  Nat.ble x0 1073741823 && Nat.ble x1 1073741823 && Nat.ble A 5368709120 &&
  LongGrid.scan (fun t => rawRow n0 n1 h x0 x1 A q1 q2 q3 L1 L2 L3 (a+t)) (b+1-a)

def signedParam (r : Nat) : Int := (r:Int)-1152921504606846976

theorem rawIntercept_eq (L q i : Nat) :
    rawIntercept L q i = intercept (signedParam L) (signedParam q) i := by
  unfold rawIntercept intercept signedParam
  rw [Int.sub_add_cancel,Int.sub_mul]
  change L + 1152921504606846976*i - q*i = _
  have h : ((1152921504606846976*i:Nat):Int) = 1152921504606846976*i :=
    Int.natCast_mul _ _
  have h' := Int.natCast_mul q i
  omega

theorem rawEnd_eq (a b n0 n1 h x0 x1 A q1 q2 q3 L1 L2 L3 : Nat) :
    rawEnd a b n0 n1 h x0 x1 A q1 q2 q3 L1 L2 L3 =
    endpoint a b n0 n1 h x0 x1 A (signedParam q1) (signedParam q2) (signedParam q3)
      (signedParam L1) (signedParam L2) (signedParam L3) := by
  simp only [rawEnd,endpoint,rowCheck,rawRow,rawIntercept_eq,Int.natCast_nonneg,
    decide_true,Bool.and_true,Int.toNat_natCast]

#print axioms rawEnd_eq
end Project
