import CubicNat
import Packed
/-! Each proof handles one row of the state quadrature mesh or the shifted
Type 1 grid. Separate declarations limit the amount of reduction the kernel
needs to keep in memory. The two scan theorems cover every required label. -/

namespace CubicKernel
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem scan_step {f : Nat → Bool} {n : Nat} (h : f n = true)
    (h' : scan f n = true) : scan f (n+1) = true := by
  rw [scan, h, h']; rfl

private theorem first0 : typeOne Packed.get 0 = true := by decide +kernel
private theorem first1 : typeOne Packed.get 1 = true := by decide +kernel
private theorem first2 : typeOne Packed.get 2 = true := by decide +kernel
private theorem first3 : typeOne Packed.get 3 = true := by decide +kernel
private theorem first4 : typeOne Packed.get 4 = true := by decide +kernel
private theorem first5 : typeOne Packed.get 5 = true := by decide +kernel
private theorem first6 : typeOne Packed.get 6 = true := by decide +kernel
private theorem first7 : typeOne Packed.get 7 = true := by decide +kernel
private theorem first8 : typeOne Packed.get 8 = true := by decide +kernel
private theorem first9 : typeOne Packed.get 9 = true := by decide +kernel
private theorem first10 : typeOne Packed.get 10 = true := by decide +kernel
private theorem first11 : typeOne Packed.get 11 = true := by decide +kernel
private theorem first12 : typeOne Packed.get 12 = true := by decide +kernel
private theorem first13 : typeOne Packed.get 13 = true := by decide +kernel
private theorem first14 : typeOne Packed.get 14 = true := by decide +kernel
private theorem first15 : typeOne Packed.get 15 = true := by decide +kernel
private theorem first16 : typeOne Packed.get 16 = true := by decide +kernel
private theorem first17 : typeOne Packed.get 17 = true := by decide +kernel
private theorem first18 : typeOne Packed.get 18 = true := by decide +kernel
private theorem first19 : typeOne Packed.get 19 = true := by decide +kernel
private theorem first20 : typeOne Packed.get 20 = true := by decide +kernel
private theorem first21 : typeOne Packed.get 21 = true := by decide +kernel
private theorem first22 : typeOne Packed.get 22 = true := by decide +kernel
private theorem first23 : typeOne Packed.get 23 = true := by decide +kernel
private theorem first24 : typeOne Packed.get 24 = true := by decide +kernel

theorem all_first : scan (typeOne Packed.get) 25 = true :=
 
    (scan_step first24
    (scan_step first23
    (scan_step first22
    (scan_step first21
    (scan_step first20
    (scan_step first19
    (scan_step first18
    (scan_step first17
    (scan_step first16
    (scan_step first15
    (scan_step first14
    (scan_step first13
    (scan_step first12
    (scan_step first11
    (scan_step first10
    (scan_step first9
    (scan_step first8
    (scan_step first7
    (scan_step first6
    (scan_step first5
    (scan_step first4
    (scan_step first3
    (scan_step first2
    (scan_step first1
    (scan_step first0 (by rfl))))))))))))))))))))))))))

#print axioms all_first

private theorem second0 : typeTwo Packed.get 0 = true := by decide +kernel
private theorem second1 : typeTwo Packed.get 1 = true := by decide +kernel
private theorem second2 : typeTwo Packed.get 2 = true := by decide +kernel
private theorem second3 : typeTwo Packed.get 3 = true := by decide +kernel
private theorem second4 : typeTwo Packed.get 4 = true := by decide +kernel
private theorem second5 : typeTwo Packed.get 5 = true := by decide +kernel
private theorem second6 : typeTwo Packed.get 6 = true := by decide +kernel
private theorem second7 : typeTwo Packed.get 7 = true := by decide +kernel
private theorem second8 : typeTwo Packed.get 8 = true := by decide +kernel
private theorem second9 : typeTwo Packed.get 9 = true := by decide +kernel
private theorem second10 : typeTwo Packed.get 10 = true := by decide +kernel
private theorem second11 : typeTwo Packed.get 11 = true := by decide +kernel
private theorem second12 : typeTwo Packed.get 12 = true := by decide +kernel

theorem all_second : scan (typeTwo Packed.get) 13 = true :=
 
    (scan_step second12
    (scan_step second11
    (scan_step second10
    (scan_step second9
    (scan_step second8
    (scan_step second7
    (scan_step second6
    (scan_step second5
    (scan_step second4
    (scan_step second3
    (scan_step second2
    (scan_step second1
    (scan_step second0 (by rfl))))))))))))))

#print axioms all_second
end CubicKernel

