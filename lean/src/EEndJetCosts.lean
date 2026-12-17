import EEndJetRisk

noncomputable section
namespace AppendixE.End.Table.Test
open Jet
set_option maxRecDepth 16000
open AppendixE.End.Ref AppendixE.End.Ref.Mid
set_option maxHeartbeats 5000000

theorem costX_ok {t x q0 : ℝ} {z q : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hq : q.Good t q0) :
    (costX z q).Good t (costP x q0) := by
  exact (Jet.Good.mul ht (Jet.Good.add (Jet.Good.add (n1_ok t) (Jet.Good.mul ht (n4_ok t) hz)) (Jet.Good.mul ht (n8_ok t) hq)) hz)

theorem feeX_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (feeX z y ell).Good t (fee x) := by
  exact (Jet.Good.bigger ht (n0p0002_ok t) (Jet.Good.add (Jet.Good.add (atomX_ok ht hz hy hell) (Jet.Good.mul ht (n0p32_ok t) (Jet.Good.sq ht (uX_ok ht hz)))) (Jet.Good.mul ht (Jet.Good.add (costX_ok ht (aX_ok ht hz hy hell) (uX_ok ht hz)) (Jet.Good.mul ht (n0p153_ok t) (bX_ok ht hz hy hell))) (Jet.Good.sq ht (n0p153_ok t)))))

theorem epsX_ok {t x q0 : ℝ} {z q : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hq : q.Good t q0) :
    (epsX z q).Good t (εBound x q0) := by
  exact (Jet.Good.div ht (Jet.Good.mul ht (pdf_ok ht (Jet.Good.sub hz (n4p81_ok t))) (Jet.Good.sq ht hq)) (n0p16_ok t))

theorem errorX_ok {t x : ℝ} {z y ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hell : ell.Good t (L x)) :
    (errorX z y ell).Good t (error x) := by
  exact (Jet.Good.add (Jet.Good.mul ht (mass_ok ht hz) (Jet.Good.mul ht (uX_ok ht hz) (Jet.Good.add (costX_ok ht (aX_ok ht hz hy hell) (uX_ok ht hz)) (Jet.Good.mul ht (n0p278_ok t) (bX_ok ht hz hy hell))))) (epsX_ok ht hz (feeX_ok ht hz hy hell)))

theorem laterX_ok {t x : ℝ} {z y : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x)) :
    (laterX z y).Good t (later x) := by
  exact (Jet.Good.sqrt ht (Jet.Good.mul ht (Jet.Good.mul ht (Jet.Good.mul ht (Jet.Good.mul ht (Jet.Good.sq ht (Jet.Good.sub hy hz)) (Jet.Good.div ht (pi_sound t) (n2_ok t))) (Jet.Good.exp ht (Jet.Good.div ht (Jet.Good.neg (Jet.Good.sq ht (Jet.Good.sub hy hz))) (n4_ok t)))) (mass_ok ht hz)) (mass_ok ht hy)))

theorem saveX_ok {t x : ℝ} {z y : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x)) :
    (saveX z y).Good t (saving x) := by
  exact (Jet.Good.mul ht (Jet.Good.mul ht (n0p08_ok t) (Jet.Good.sub hy hz)) (Jet.Good.add (firstX_ok ht (Jet.Good.right ht hz)) (Jet.Good.mul ht (Jet.Good.sub (Jet.Good.radius ht hz) (Jet.Good.div ht (Jet.Good.sub hy hz) (n2_ok t))) (surv_ok ht (Jet.Good.right ht hz)))))

theorem save2X_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (save2X z).Good t (saving2 x) := by
  exact (Jet.Good.mul ht (Jet.Good.mul ht (n0p00078_ok t) (mass_ok ht hz)) (varX_ok ht hz))

theorem totalX_ok {t x : ℝ} {z y u a ell : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hy : y.Good t (N x))
    (hu : u.Good t (N (N x)))
    (ha : a.Good t (N (N (N x))))
    (hell : ell.Good t (L x)) :
    (totalX z y u a ell).Good t (Mid.total x) := by
  exact (Jet.Good.sub (Jet.Good.sub (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (ray_ok ht (Jet.Good.right ht hz) hy) (pairX_ok ht hz hy hell)) (laterX_ok ht hy hu)) (laterX_ok ht hu ha)) (Jet.Good.mul ht (n0p16691_ok t) (surv_ok ht (Jet.Good.right ht ha)))) (errorX_ok ht hz hy hell)) (saveX_ok ht hy hu)) (save2X_ok ht hy))

end AppendixE.End.Table.Test
