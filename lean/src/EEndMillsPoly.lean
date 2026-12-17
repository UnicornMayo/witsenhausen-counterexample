import EEndNormal

/-! A rational approximation to the Mills ratio. Its relative error
is bounded globally on [-0.6,∞) by a polynomial differential inequality.
The certificate is coefficientwise in the shifted variable x+0.6. -/
noncomputable section
namespace AppendixE.End.Ref.Mid.Mills
open Real Set Filter Topology MeasureTheory
set_option maxHeartbeats 8500000
set_option maxRecDepth 6000

def p (x : ℝ) := 911708639224187+x*(1514426121074662+x*(1273145805447142+x*(694699956516162+x*(267930992657935+x*(75357265902828+x*(15457005203645+x*(2240771490736+x*(210663689512+x*(10000000000)))))))))
def p' (x : ℝ) := 1514426121074662+x*(2546291610894284+x*(2084099869548486+x*(1071723970631740+x*(376786329514140+x*(92742031221870+x*(15685400435152+x*(1685309516096+x*(90000000000))))))))

theorem deriv_p (x : ℝ) : HasDerivAt p (p' x) x := by
  have hi := hasDerivAt_id' x
  refine ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul (hasDerivAt_const x (10000000000:ℝ))).const_add 210663689512)).const_add 2240771490736)).const_add 15457005203645)).const_add 75357265902828)).const_add 267930992657935)).const_add 694699956516162)).const_add 1273145805447142)).const_add 1514426121074662)).const_add 911708639224187).congr_deriv ?_

  simp only [Pi.mul_apply]
  unfold p'
  ring

def q (x : ℝ) := 418608411126293+x*(1138712317112382+x*(1448310565595276+x*(1138020373849040+x*(614243174776300+x*(239138772763525+x*(68433832485083+x*(14329205998716+x*(2124373277028+x*(204663689512+x*(10000000000))))))))))
def q' (x : ℝ) := 1138712317112382+x*(2896621131190552+x*(3414061121547120+x*(2456972699105200+x*(1195693863817625+x*(410602994910498+x*(100304441991012+x*(16994986216224+x*(1841973205608+x*(100000000000)))))))))

theorem deriv_q (x : ℝ) : HasDerivAt q (q' x) x := by
  have hi := hasDerivAt_id' x
  refine ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul ((hi.mul (hasDerivAt_const x (10000000000:ℝ))).const_add 204663689512)).const_add 2124373277028)).const_add 14329205998716)).const_add 68433832485083)).const_add 239138772763525)).const_add 614243174776300)).const_add 1138020373849040)).const_add 1448310565595276)).const_add 1138712317112382)).const_add 418608411126293).congr_deriv ?_

  simp only [Pi.mul_apply]
  unfold q'
  ring

theorem positive {x : ℝ} (hx : 0 ≤ x) : 0 < q x := by unfold q;positivity

theorem pbound {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p x ∧ p x ≤ 3*q x := by
  unfold p q
  exact ⟨by positivity,by linarith only [pow_nonneg hx 1,pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 7,pow_nonneg hx 8,pow_nonneg hx 9,pow_nonneg hx 10]⟩

def residual (x : ℝ) := p' x*q x-p x*q' x-(x-0.6)*p x*q x

theorem der_upper {x : ℝ} (hx : 0 ≤ x) :
    residual x ≤ -0.99999996*(q x)^2 := by
  unfold residual p p' q q'
  linarith only [pow_nonneg hx 1,pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 7,pow_nonneg hx 8,pow_nonneg hx 9,pow_nonneg hx 10,pow_nonneg hx 11,pow_nonneg hx 12,pow_nonneg hx 13,pow_nonneg hx 14,pow_nonneg hx 15,pow_nonneg hx 16,pow_nonneg hx 17,pow_nonneg hx 18,pow_nonneg hx 19,pow_nonneg hx 20]

theorem der_lower {x : ℝ} (hx : 0 ≤ x) :
    -1.00000004*(q x)^2 ≤ residual x := by
  unfold residual p p' q q'
  linarith only [pow_nonneg hx 1,pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 7,pow_nonneg hx 8,pow_nonneg hx 9,pow_nonneg hx 10,pow_nonneg hx 11,pow_nonneg hx 12,pow_nonneg hx 13,pow_nonneg hx 14,pow_nonneg hx 15,pow_nonneg hx 16,pow_nonneg hx 17,pow_nonneg hx 18,pow_nonneg hx 19,pow_nonneg hx 20]

#print axioms der_upper
#print axioms der_lower
end AppendixE.End.Ref.Mid.Mills
