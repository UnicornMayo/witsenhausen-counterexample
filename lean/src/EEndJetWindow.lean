import EEndJetCosts

noncomputable section
namespace AppendixE.End.Table.Test
open Jet
set_option maxRecDepth 16000
open AppendixE.End.Ref AppendixE.End.Ref.Mid
set_option maxHeartbeats 5000000

theorem hX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (hX z).Good t (Mid.h x (AppendixE.End.Ref.right x)) := by
  exact (Jet.Good.add (Jet.Good.add (Jet.Good.add hz (n5p145_ok t)) (Jet.Good.mul ht (n0p052_ok t) hz)) (Jet.Good.mul ht (Jet.Good.add (n0p277_ok t) (Jet.Good.mul ht (n0p0008_ok t) hz)) (Jet.Good.sub (Jet.Good.right ht hz) hz)))

theorem wX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (wX z).Good t (Mid.w x (AppendixE.End.Ref.right x)) := by
  exact (Jet.Good.sub (Jet.Good.add hz (n7p93_ok t)) (hX_ok ht hz))

theorem cutX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (cutX z).Good t (Mid.cut x (AppendixE.End.Ref.right x)) := by
  exact (Jet.Good.sub (Jet.Good.div ht (Jet.Good.add (Jet.Good.add hz (n7p93_ok t)) (hX_ok ht hz)) (n2_ok t)) (Jet.Good.div ht (n2p125_ok t) (wX_ok ht hz)))

theorem creditX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (creditX z).Good t (Mid.I x (AppendixE.End.Ref.right x)) := by
  exact (Jet.Good.sub (Jet.Good.sub (Jet.Good.add (Jet.Good.mul ht (Jet.Good.sub (n0p17_ok t) (n0p000036_ok t)) (surv_ok ht (Jet.Good.right ht hz))) (ray_ok ht (Jet.Good.right ht hz) (hX_ok ht hz))) (Jet.Good.mul ht (Jet.Good.mul ht (n0p08_ok t) (wX_ok ht hz)) (firstX_ok ht (cutX_ok ht hz)))) (ray_ok ht (Jet.Good.add hz (n7p93_ok t)) (Jet.Good.add hz (n7p93_ok t))))

theorem debitX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (debitX z).Good t (Mid.debit x) := by
  exact (Jet.Good.add (Jet.Good.add (n0p021_ok t) (Jet.Good.mul ht (n0p0008_ok t) (Jet.Good.sub hz (n7p30_ok t)))) (Jet.Good.mul ht (n0p0001_ok t) (Jet.Good.sq ht (Jet.Good.sub hz (n7p30_ok t)))))

theorem corrX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (corrX z).Good t (Mid.corr x (AppendixE.End.Ref.right x)) := by
  exact (Jet.Good.mul ht (Jet.Good.mul ht (n0p08_ok t) (Jet.Good.add (n0p277_ok t) (Jet.Good.mul ht (n0p0008_ok t) hz))) (Jet.Good.div ht (Jet.Good.sub (Jet.Good.mul ht (hX_ok ht hz) (Jet.Good.sub (surv_ok ht (Jet.Good.right ht hz)) (surv_ok ht (cutX_ok ht hz)))) (Jet.Good.mul ht (n25_ok t) (Jet.Good.sub (pdf_ok ht (Jet.Good.right ht hz)) (pdf_ok ht (cutX_ok ht hz))))) (pdf_ok ht (Jet.Good.right ht hz))))

theorem derivX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (derivX z).Good t (Mid.i x (AppendixE.End.Ref.right x)) := by
  exact (Jet.Good.add (Jet.Good.sub (Jet.Good.add (Jet.Good.neg (n0p17_ok t)) (n0p000036_ok t)) (Jet.Good.mul ht (n0p04_ok t) (Jet.Good.sq ht (Jet.Good.sub (hX_ok ht hz) (Jet.Good.right ht hz))))) (corrX_ok ht hz))

theorem testX_ok {t x q0 m0 : ℝ} {z q m : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hq : q.Good t q0)
    (hm : m.Good t m0) :
    (testX z q m).Good t (Mid.test q0 m0 x (AppendixE.End.Ref.right x)) := by
  exact (Jet.Good.add (Jet.Good.sub (Jet.Good.sub (Jet.Good.mul ht (n0p04_ok t) (Jet.Good.sq ht (Jet.Good.sub (Jet.Good.right ht hz) hz))) (Jet.Good.mul ht hq (Jet.Good.sq ht (Jet.Good.add (Jet.Good.sub (Jet.Good.right ht hz) hz) (Jet.Good.mul ht hm hz))))) (Jet.Good.mul ht (n0p085_ok t) (Jet.Good.sub (Jet.Good.right ht hz) (Jet.Good.right ht hz)))) (derivX_ok ht hz))

theorem errX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (errX z).Good t (Mid.err x) := by
  exact (Jet.Good.add (Jet.Good.add (Jet.Good.mul ht (n0p036_ok t) (Jet.Good.sq ht hz)) (Jet.Good.mul ht (n0p48_ok t) (Jet.Good.cube ht hz))) (Jet.Good.sq ht (Jet.Good.add (Jet.Good.mul ht (n1p44_ok t) (Jet.Good.sq ht hz)) (Jet.Good.mul ht (n0p01312_ok t) hz))))

theorem sizeX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (sizeX z).Good t (Mid.size x) := by
  exact (Jet.Good.mul ht (n0p036_ok t) (Jet.Good.add (n4p2_ok t) (Jet.Good.mul ht (n0p14_ok t) hz)))

theorem netX_ok {t x : ℝ} {z y u a ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hu : u.Good t (N (N x)))
    (ha : a.Good t (N (N (N x))))
    (hell : ell.Good t (L x)) :
    (netX z y u a ell).Good t (Mid.net x) := by
  exact (Jet.Good.sub (Jet.Good.sub (creditX_ok ht hz) (totalX_ok ht hz hy hu ha hell)) (Jet.Good.div ht (Jet.Good.mul ht (Jet.Good.mul ht (pdf_ok ht (Jet.Good.right ht hz)) (Jet.Good.sq ht (debitX_ok ht hz))) (n100_ok t)) (n23_ok t)))

theorem downX_ok {t x : ℝ} {z b elln : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hb : b.Good t (N (-x)))
    (helln : elln.Good t (L (-x))) :
    (downX z b elln).Good t (Mid.test 0.00144 0.14 x (AppendixE.End.Ref.right x)+Mid.lower x-Mid.err (Mid.size x)) := by
  exact (Jet.Good.sub (Jet.Good.add (testX_ok ht hz (n0p00144_ok t) (n0p14_ok t)) (lowerX_ok ht hz hb helln)) (errX_ok ht (sizeX_ok ht hz)))

theorem upX_ok {t x : ℝ} {z b elln : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hb : b.Good t (N (-x)))
    (helln : elln.Good t (L (-x))) :
    (upX z b elln).Good t (Mid.test 0.0008 0.08 x (AppendixE.End.Ref.right x)+Mid.upper x+0.0003) := by
  exact (Jet.Good.add (Jet.Good.add (testX_ok ht hz (n0p0008_ok t) (n0p08_ok t)) (upperX_ok ht hz hb helln)) (n0p0003_ok t))

theorem targetX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (_hz : z.Good t x) :
    (targetX z).Good t ((-1.46/1000000:ℝ)) := by
  exact (Jet.Good.div ht (Jet.Good.neg (n1p46_ok t)) (n1000000_ok t))

end AppendixE.End.Table.Test
