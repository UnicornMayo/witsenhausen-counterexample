import EOddsFGroup
open AppendixE.Odds.Intv
namespace AppendixE.Odds.Arc
set_option maxHeartbeats 2500000

theorem fs1 : FChecks 5.8 6.4 (-0.64) 2.4 l1 ∧ FChecks 5.8 6.4 (-2.4) (-(-0.64)) r1 := by
  constructor <;> constructor <;> norm_num [Intv.val,Intv.D,l1,r1,max_def,min_def]

theorem fs2 : FChecks 5.8 6.1 2.4 3.75 l2 ∧ FChecks 5.8 6.1 (-3.75) (-2.4) r2 := by
  constructor <;> constructor <;> norm_num [Intv.val,Intv.D,l2,r2,max_def,min_def]

theorem fs3 : FChecks 6.1 6.4 2.4 4.5 l3 ∧ FChecks 6.1 6.4 (-4.5) (-2.4) r3 := by
  constructor <;> constructor <;> norm_num [Intv.val,Intv.D,l3,r3,max_def,min_def]

theorem fs4 : FChecks 6.4 8.26 (-0.64) 4.3 l4 ∧ FChecks 6.4 8.26 (-4.3) (-(-0.64)) r4 := by
  constructor <;> constructor <;> norm_num [Intv.val,Intv.D,l4,r4,max_def,min_def]

theorem fs5 : FChecks 6.4 6.75 4.3 6.08 l5 ∧ FChecks 6.4 6.75 (-6.08) (-4.3) r5 := by
  constructor <;> constructor <;> norm_num [Intv.val,Intv.D,l5,r5,max_def,min_def]

theorem fs6 : FChecks 6.75 8.26 4.3 6.75 l6 ∧ FChecks 6.75 8.26 (-6.75) (-4.3) r6 := by
  constructor <;> constructor <;> norm_num [Intv.val,Intv.D,l6,r6,max_def,min_def]

#print axioms fs6
end AppendixE.Odds.Arc
