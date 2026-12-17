import EEndJetTail

noncomputable section
namespace AppendixE.End.Table.Test
open Jet
set_option maxRecDepth 16000
open AppendixE.End.Ref AppendixE.End.Ref.Mid
set_option maxHeartbeats 5000000

theorem ratioR_ok {t x : ℝ} {z y : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (gg : Guess) :
    (ratioR z y gg).Good t (L x) := by
  exact (Jet.Good.log ht (Jet.Good.div ht (mass_ok ht hz) (mass_ok ht hy)) gg)

theorem ratioL_ok {t x : ℝ} {z b : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hb : b.Good t (N (-x)))
    (gn : Guess) :
    (ratioL z b gn).Good t (L (-x)) := by
  rw [L,even_mass x,←even_mass (N (-x))]
  exact (Jet.Good.log ht (Jet.Good.div ht (mass_ok ht hz) (mass_ok ht (Jet.Good.neg hb))) gn)

theorem tiltR_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (tiltR z y ell).Good t (tilt x) := by
  exact (Jet.Good.div ht (Jet.Good.neg hell) (Jet.Good.sub hy hz))

theorem tiltL_ok {t x : ℝ} {z b elln : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hb : b.Good t (N (-x)))
    (helln : elln.Good t (L (-x))) :
    (tiltL z b elln).Good t (tilt (-x)) := by
  exact (Jet.Good.div ht (Jet.Good.neg helln) (Jet.Good.sub hb (Jet.Good.neg hz)))

theorem pivotR_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (pivotR z y ell).Good t (pivot x) := by
  exact (Jet.Good.sub (Jet.Good.div ht (Jet.Good.sub hy hz) (n2_ok t)) (tiltR_ok ht hz hy hell))

theorem pivotL_ok {t x : ℝ} {z b elln : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hb : b.Good t (N (-x)))
    (helln : elln.Good t (L (-x))) :
    (pivotL z b elln).Good t (pivot (-x)) := by
  exact (Jet.Good.sub (Jet.Good.div ht (Jet.Good.sub hb (Jet.Good.neg hz)) (n2_ok t)) (tiltL_ok ht hz hb helln))

theorem weightR_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (weightR z y ell).Good t (weight x) := by
  exact (Jet.Good.mul ht (phi_sound t) (Jet.Good.exp ht (Jet.Good.div ht (Jet.Good.neg (Jet.Good.sq ht (pivotR_ok ht hz hy hell))) (n2_ok t))))

theorem weightL_ok {t x : ℝ} {z b elln : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hb : b.Good t (N (-x)))
    (helln : elln.Good t (L (-x))) :
    (weightL z b elln).Good t (weight (-x)) := by
  exact (Jet.Good.mul ht (phi_sound t) (Jet.Good.exp ht (Jet.Good.div ht (Jet.Good.neg (Jet.Good.sq ht (pivotL_ok ht hz hb helln))) (n2_ok t))))

theorem chiX_ok {t x q0 : ℝ} {z q : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hq : q.Good t q0) :
    (chiX z q).Good t (Heat.Chi.cap x q0) := by
  exact (Jet.Good.add (Jet.Good.sub (pi_sound t) (Jet.Good.div ht (Jet.Good.mul ht (Jet.Good.mul ht (Jet.Good.mul ht (n4_ok t) (n0p964_ok t)) hq) (Jet.Good.div ht (n52_ok t) (n27_ok t))) (Jet.Good.sq ht hz))) (Jet.Good.div ht (Jet.Good.mul ht (n36_ok t) (Jet.Good.sq ht hq)) (Jet.Good.pow4 ht hz)))

theorem capX_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (capX z y ell).Good t (cap x) := by
  exact (Jet.Good.mul ht (weightR_ok ht hz hy hell) (chiX_ok ht (Jet.Good.div ht (Jet.Good.sub hy hz) (n2_ok t)) (Jet.Good.div ht (Jet.Good.sub (n1_ok t) (Jet.Good.sq ht (tiltR_ok ht hz hy hell))) (n2_ok t))))

theorem lowerX_ok {t x : ℝ} {z b elln : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hb : b.Good t (N (-x)))
    (helln : elln.Good t (L (-x))) :
    (lowerX z b elln).Good t (Mid.lower x) := by
  exact (Jet.Good.mul ht (Jet.Good.mul ht (weightL_ok ht hz hb helln) (Jet.Good.sub (pi_sound t) (Jet.Good.div ht (n4_ok t) (Jet.Good.sq ht (Jet.Good.div ht (Jet.Good.sub hb (Jet.Good.neg hz)) (n2_ok t)))))) (Jet.Good.div ht (Jet.Good.sub hb (Jet.Good.neg hz)) (n2_ok t)))

theorem upperX_ok {t x : ℝ} {z b elln : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hb : b.Good t (N (-x)))
    (helln : elln.Good t (L (-x))) :
    (upperX z b elln).Good t (Mid.upper x) := by
  exact (Jet.Good.mul ht (Jet.Good.mul ht (n1p254_ok t) (Jet.Good.exp ht (Jet.Good.div ht (Jet.Good.neg (Jet.Good.sq ht (pivotL_ok ht hz hb helln))) (n2_ok t)))) (Jet.Good.sub (Jet.Good.sub hb (Jet.Good.neg hz)) (pivotL_ok ht hz hb helln)))

theorem pairX_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (pairX z y ell).Good t (binary x) := by
  exact (Jet.Good.mul ht (Jet.Good.mul ht (mass_ok ht hz) (Jet.Good.sub hy hz)) (capX_ok ht hz hy hell))

theorem aX_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (aX z y ell).Good t (slope2 x) := by
  exact (Jet.Good.div ht (Jet.Good.mul ht (Jet.Good.mul ht (n0p126_ok t) (Jet.Good.cube ht (Jet.Good.sub hy hz))) (capX_ok ht hz hy hell)) (n2_ok t))

theorem bX_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (bX z y ell).Good t (slope3 x) := by
  exact (Jet.Good.div ht (Jet.Good.mul ht (Jet.Good.mul ht (n0p076_ok t) (Jet.Good.pow4 ht (Jet.Good.sub hy hz))) (capX_ok ht hz hy hell)) (n6_ok t))

theorem atomX_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (atomX z y ell).Good t (atom x) := by
  exact (Jet.Good.div ht (Jet.Good.mul ht (Jet.Good.sub hy hz) (capX_ok ht hz hy hell)) (n2_ok t))

theorem uX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (uX z).Good t (Mid.moment x) := by
  exact (Jet.Good.mul ht (Jet.Good.sq ht (n0p036_ok t)) (varX_ok ht hz))

end AppendixE.End.Table.Test
