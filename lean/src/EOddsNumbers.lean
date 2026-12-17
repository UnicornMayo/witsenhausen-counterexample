import EOddsCeiling

namespace AppendixE.Odds.Arc.Scalar
open Intv
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem caps1 : Caps 5.8 6.4 (-0.64) 2.4 l1 r1 ∧ Caps 5.8 6.4 (-2.4) (-(-0.64)) r1 l1 := by
  constructor
  · apply test 0.02042311379236540908 0.00412531719567435246 0.00167773182826371305 <;>
      norm_num [l1,r1,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]
  · apply test 0.04547409907402125834 0.01076895317808120554 0.00431784000763264265 <;>
      norm_num [l1,r1,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]

theorem caps2 : Caps 5.8 6.1 2.4 3.75 l2 r2 ∧ Caps 5.8 6.1 (-3.75) (-2.4) r2 l2 := by
  constructor
  · apply test 0.00412531719567517732 0.00185658859123822044 0.00121232981868672502 <;>
      norm_num [l2,r2,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]
  · apply test 0.07894415572843722917 0.04547409907401216145 0.02934454680502799825 <;>
      norm_num [l2,r2,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]

theorem caps3 : Caps 6.1 6.4 2.4 4.5 l3 r3 ∧ Caps 6.1 6.4 (-4.5) (-2.4) r3 l3 := by
  constructor
  · apply test 0.00266207722635804266 0.00076674653577376781 0.00049192102000035465 <;>
      norm_num [l3,r3,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]
  · apply test 0.06902032358498136344 0.02934454680502799825 0.01849393386236721296 <;>
      norm_num [l3,r3,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]

theorem caps4 : Caps 6.4 8.26 (-0.64) 4.3 l4 r4 ∧ Caps 6.4 8.26 (-4.3) (-(-0.64)) r4 l4 := by
  constructor
  · apply test 0.00818870101437489326 0.00055546330547750361 0.00002011685880318245 <;>
      norm_num [l4,r4,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]
  · apply test 0.04093753102139575939 0.00431784000763264265 0.00014317373747472226 <;>
      norm_num [l4,r4,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]

theorem caps5 : Caps 6.4 6.75 4.3 6.08 l5 r5 ∧ Caps 6.4 6.75 (-6.08) (-4.3) r5 l5 := by
  constructor
  · apply test 0.00055546330547761463 0.00018204621036698783 0.00010718229934459728 <;>
      norm_num [l5,r5,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]
  · apply test 0.07955950871823563864 0.04093753102138757149 0.02355963074513329689 <;>
      norm_num [l5,r5,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]

theorem caps6 : Caps 6.75 8.26 4.3 6.75 l6 r6 ∧ Caps 6.75 8.26 (-6.75) (-4.3) r6 l6 := by
  constructor
  · apply test 0.00031967024007106864 0.00006976957719599012 0.00000484602974883642 <;>
      norm_num [l6,r6,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]
  · apply test 0.05958731876199203914 0.02355963074513329689 0.00148260834367844297 <;>
      norm_num [l6,r6,Intv.val,Intv.D,A,T,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1]

#print axioms caps1
#print axioms caps6
end AppendixE.Odds.Arc.Scalar
