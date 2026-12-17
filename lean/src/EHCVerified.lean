import EHCSound
import EHCRow00
import EHCRow01
import EHCRow02
import EHCRow03
import EHCRow04
import EHCRow05
import EHCRow06
import EHCRow07
import EHCRow08
import EHCRow09
import EHCRow10
import EHCRow11
import EHCRow12
import EHCRow13
import EHCRow14
import EHCRow15
import EHCRow16
import EHCRow17
import EHCRow18

/-! All 19 dyadic expansion points and all 82 real coefficients at
each point. The dyadic bounds are the supplied endpoints themselves. -/
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000


theorem verified00 : a00.Verified goal00 := by
  apply Arg.verified _ checked00
  constructor <;> norm_num [val,D,a00]

theorem verified01 : a01.Verified goal01 := by
  apply Arg.verified _ checked01
  constructor <;> norm_num [val,D,a01]

theorem verified02 : a02.Verified goal02 := by
  apply Arg.verified _ checked02
  constructor <;> norm_num [val,D,a02]

theorem verified03 : a03.Verified goal03 := by
  apply Arg.verified _ checked03
  constructor <;> norm_num [val,D,a03]

theorem verified04 : a04.Verified goal04 := by
  apply Arg.verified _ checked04
  constructor <;> norm_num [val,D,a04]

theorem verified05 : a05.Verified goal05 := by
  apply Arg.verified _ checked05
  constructor <;> norm_num [val,D,a05]

theorem verified06 : a06.Verified goal06 := by
  apply Arg.verified _ checked06
  constructor <;> norm_num [val,D,a06]

theorem verified07 : a07.Verified goal07 := by
  apply Arg.verified _ checked07
  constructor <;> norm_num [val,D,a07]

theorem verified08 : a08.Verified goal08 := by
  apply Arg.verified _ checked08
  constructor <;> norm_num [val,D,a08]

theorem verified09 : a09.Verified goal09 := by
  apply Arg.verified _ checked09
  constructor <;> norm_num [val,D,a09]

theorem verified10 : a10.Verified goal10 := by
  apply Arg.verified _ checked10
  constructor <;> norm_num [val,D,a10]

theorem verified11 : a11.Verified goal11 := by
  apply Arg.verified _ checked11
  constructor <;> norm_num [val,D,a11]

theorem verified12 : a12.Verified goal12 := by
  apply Arg.verified _ checked12
  constructor <;> norm_num [val,D,a12]

theorem verified13 : a13.Verified goal13 := by
  apply Arg.verified _ checked13
  constructor <;> norm_num [val,D,a13]

theorem verified14 : a14.Verified goal14 := by
  apply Arg.verified _ checked14
  constructor <;> norm_num [val,D,a14]

theorem verified15 : a15.Verified goal15 := by
  apply Arg.verified _ checked15
  constructor <;> norm_num [val,D,a15]

theorem verified16 : a16.Verified goal16 := by
  apply Arg.verified _ checked16
  constructor <;> norm_num [val,D,a16]

theorem verified17 : a17.Verified goal17 := by
  apply Arg.verified _ checked17
  constructor <;> norm_num [val,D,a17]

theorem verified18 : a18.Verified goal18 := by
  apply Arg.verified _ checked18
  constructor <;> norm_num [val,D,a18]


def rows : List (Arg × List R) := [
  (a00,goal00),
  (a01,goal01),
  (a02,goal02),
  (a03,goal03),
  (a04,goal04),
  (a05,goal05),
  (a06,goal06),
  (a07,goal07),
  (a08,goal08),
  (a09,goal09),
  (a10,goal10),
  (a11,goal11),
  (a12,goal12),
  (a13,goal13),
  (a14,goal14),
  (a15,goal15),
  (a16,goal16),
  (a17,goal17),
  (a18,goal18)]

theorem lengths : rows.length=19 ∧ (rows.all fun r => r.2.length == 82)=true := by
  decide +kernel

theorem all_checked : ∀ row ∈ rows, row.1.Verified row.2 := by
  simp only [rows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨verified00,verified01,verified02,verified03,verified04,verified05,verified06,verified07,verified08,verified09,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18⟩

theorem centers {a : Arg} {t : List R} (h : (a,t) ∈ rows) {n : ℕ} (hn : n < 82) :
    Hit (t[n]?.getD (R.z 0))
      ((val a.d)^(n+1)*heat (val a.d) (val a.l) n) := by
  obtain ⟨hd,hg⟩ := all_checked _ h
  rw [←center_eq hd]
  exact hg n hn

#print axioms all_checked
#print axioms centers
#print axioms lengths
end AppendixE.Series.Numeric
