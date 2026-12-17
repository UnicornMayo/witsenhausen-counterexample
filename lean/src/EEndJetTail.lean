import EEndJetNumerals
import EEndMiddleScalar

noncomputable section
namespace AppendixE.End.Table.Test
open Jet
set_option maxRecDepth 16000
open AppendixE.End.Ref AppendixE.End.Ref.Mid
set_option maxHeartbeats 5000000

theorem pPoly_ok {t x : ℝ} {t0 : Jet} (ht : |t| ≤ 1)
    (ht0 : t0.Good t x) :
    (pPoly t0).Good t (Mills.p x) := by
  exact (Jet.Good.add (n911708639224187_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n1514426121074662_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n1273145805447142_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n694699956516162_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n267930992657935_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n75357265902828_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n15457005203645_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n2240771490736_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n210663689512_ok t) (Jet.Good.mul ht ht0 (n10000000000_ok t)))))))))))))))))))

theorem qPoly_ok {t x : ℝ} {t0 : Jet} (ht : |t| ≤ 1)
    (ht0 : t0.Good t x) :
    (qPoly t0).Good t (Mills.q x) := by
  exact (Jet.Good.add (n418608411126293_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n1138712317112382_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n1448310565595276_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n1138020373849040_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n614243174776300_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n239138772763525_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n68433832485083_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n14329205998716_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n2124373277028_ok t) (Jet.Good.mul ht ht0 (Jet.Good.add (n204663689512_ok t) (Jet.Good.mul ht ht0 (n10000000000_ok t)))))))))))))))))))))

theorem pdf_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (pdf z).Good t (γ x) := by
  have he : γ x=AppendixA.phi 0*Real.exp (-(x/5)^2/2)/5 := by
    unfold γ AppendixD.Force.gamma AppendixA.phi
    rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero]
    ring
  rw [he]
  exact (Jet.Good.div ht (Jet.Good.mul ht (phi_sound t) (Jet.Good.exp ht (Jet.Good.div ht (Jet.Good.neg (Jet.Good.sq ht (Jet.Good.div ht hz (n5_ok t)))) (n2_ok t)))) (n5_ok t))

theorem primitive_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (primitive z).Good t (Mills.approx x) := by
  exact (Jet.Good.mul ht (Jet.Good.mul ht (n5_ok t) (pdf_ok ht hz)) (Jet.Good.div ht (pPoly_ok ht (Jet.Good.add (Jet.Good.div ht hz (n5_ok t)) (n0p6_ok t))) (qPoly_ok ht (Jet.Good.add (Jet.Good.div ht hz (n5_ok t)) (n0p6_ok t)))))

theorem surv_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (surv z).Good t (tail x) := by
  exact (Jet.Good.widen ht hz (primitive_ok ht hz))

theorem mass_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (mass z).Good t (M x) := by
  rw [show M x=tail (AppendixE.End.Ref.left x)-tail (AppendixE.End.Ref.right x) by linarith only [mass_tail x]]
  exact (Jet.Good.sub (surv_ok ht (Jet.Good.left ht hz)) (surv_ok ht (Jet.Good.right ht hz)))

theorem mean_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (mean z).Good t (b x) := by
  rw [mean_eq]
  exact (Jet.Good.div ht (Jet.Good.mul ht (n25_ok t) (Jet.Good.sub (pdf_ok ht (Jet.Good.left ht hz)) (pdf_ok ht (Jet.Good.right ht hz)))) (mass_ok ht hz))

theorem varX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (varX z).Good t (variance x) := by
  exact (Jet.Good.sub (Jet.Good.add (n25_ok t) (Jet.Good.div ht (Jet.Good.mul ht (n25_ok t) (Jet.Good.sub (Jet.Good.mul ht (Jet.Good.left ht hz) (pdf_ok ht (Jet.Good.left ht hz))) (Jet.Good.mul ht (Jet.Good.right ht hz) (pdf_ok ht (Jet.Good.right ht hz))))) (mass_ok ht hz))) (Jet.Good.sq ht (mean_ok ht hz)))

theorem ray_ok {t x q0 : ℝ} {z q : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x)
    (hq : q.Good t q0) :
    (ray z q).Good t (keep x q0) := by
  rw [keep_eq]
  exact (Jet.Good.mul ht (n0p04_ok t) (Jet.Good.add (Jet.Good.mul ht (Jet.Good.add (n25_ok t) (Jet.Good.sq ht hq)) (surv_ok ht hz)) (Jet.Good.mul ht (Jet.Good.mul ht (n25_ok t) (Jet.Good.sub hz (Jet.Good.mul ht (n2_ok t) hq))) (pdf_ok ht hz))))

theorem firstX_ok {t x : ℝ} {z : Jet} (ht : |t| ≤ 1)
    (hz : z.Good t x) :
    (firstX z).Good t (excess x) := by
  rw [excess_eq]
  exact (Jet.Good.sub (Jet.Good.mul ht (n25_ok t) (pdf_ok ht hz)) (Jet.Good.mul ht hz (surv_ok ht hz)))

end AppendixE.End.Table.Test
