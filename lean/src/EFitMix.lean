import EFitTrialRat

/-! Rational witnesses for two-width Gaussian trial envelopes. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set Stop
set_option maxHeartbeats 11000000
set_option maxRecDepth 19000

def B0 : QMix := ⟨(5/8),(5/9),(15/28),(26923789/100000000),(71796771/100000000),(28782741/50000000)⟩
theorem valid0 : Valid B0.real := by
  have hh := build (q:=(5/2)) (r:=(15/2)) (Q:=(63245553/100000000)) (R:=(36514837/100000000))
    (U:=(26923789/100000000)) (V:=(71796771/100000000)) (W:=(28782741/50000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [B0,QMix.real,scale] at hh ⊢
  exact hh

def B1 : QMix := ⟨(29/48),(119/218),(9/17),(14515523/50000000),(77060183/100000000),(30852391/50000000)⟩
theorem valid1 : Valid B1.real := by
  have hh := build (q:=(29/10)) (r:=9) (Q:=(58722021/100000000)) (R:=(33333333/100000000))
    (U:=(14515523/50000000)) (V:=(77060183/100000000)) (W:=(30852391/50000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [B1,QMix.real,scale] at hh ⊢
  exact hh

def B2 : QMix := ⟨(17/29),(141/262),(107/204),(7798429/25000000),(83024343/100000000),(66531301/100000000)⟩
theorem valid2 : Valid B2.real := by
  have hh := build (q:=(17/5)) (r:=(107/10)) (Q:=(27116307/50000000)) (R:=(7642723/25000000))
    (U:=(7798429/25000000)) (V:=(83024343/100000000)) (W:=(66531301/100000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [B2,QMix.real,scale] at hh ⊢
  exact hh

def B3 : QMix := ⟨(4/7),(42/79),(64/123),(16850591/50000000),(89727507/100000000),(35954777/50000000)⟩
theorem valid3 : Valid B3.real := by
  have hh := build (q:=4) (r:=(64/5)) (Q:=(1/2)) (R:=(27950849/100000000))
    (U:=(16850591/50000000)) (V:=(89727507/100000000)) (W:=(35954777/50000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [B3,QMix.real,scale] at hh ⊢
  exact hh

def B4 : QMix := ⟨(9/16),(93/176),(141/272),(35072217/100000000),(5911421/6250000),(76082321/100000000)⟩
theorem valid4 : Valid B4.real := by
  have hh := build (q:=(9/2)) (r:=(141/10)) (Q:=(11785113/25000000)) (R:=(13315591/50000000))
    (U:=(35072217/100000000)) (V:=(5911421/6250000)) (W:=(76082321/100000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [B4,QMix.real,scale] at hh ⊢
  exact hh
end AppendixE.Fit.GT
