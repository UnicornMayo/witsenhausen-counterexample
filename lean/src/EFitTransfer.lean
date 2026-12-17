import EFitWeight
import EFitTail
import EFitDecay

/-! Posterior derivative inequality applied directly to the exact remainders. -/
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Real AppendixA
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

namespace Pair

private theorem loss_alg (p r d x f g u v : ℝ) (hp : 0 < p) (hr : 0 < r) (hu : r ≤ 1)
    (hd : 5.8 ≤ d) :
    p*((1-r)*(u-d*r*f)+r*(d*(1-r)*g-v))^2 ≤
    p*(1-r)*(u^2+d^2/4*f^2) + p*r*(v^2+d^2/4*g^2)+
     (p*(1-r)*r*(d*(1-r)-x)*(d*(g^2-f^2)-(x-d*r)*(f-g)^2) +
       p*(1-r)*r*(d*(2*g*(-v)-2*f*u) -
        ((1-d*(d*r*(1-r)))*(f-g)^2+(x-d*r)*(2*(f-g)*(u- -v))))) := by
  rw [←sub_nonneg]
  have h₀ : 0 ≤ 1-r := sub_nonneg.mpr hu
  have hK : 0 ≤ d^2/4-1 := by nlinarith
  have hh : 0 ≤ p*(d^2*(r-1/2)^2*((1-r)*f+r*g)^2+
    r*(1-r)*((d^2/4-1)*(f-g)^2+(x*f-u-((x-d)*g+v))^2)) := by positivity
  exact hh.trans (le_of_eq (by ring))

variable (P : Pair) (M N : Law)
def J (x : ℝ) := P.m*phi x * P.r x
theorem dJ (x : ℝ) : HasDerivAt P.J (P.J x * (P.d*P.s x-x)) x :=
  (((Free.dphi x).const_mul P.m).mul (P.dr x)).congr_deriv (by unfold J aR;ring)

private theorem J_total {F G : ℝ → ℝ} (hu : ∀ x, 0 ≤ F x) (hv : ∀ x, 0 ≤ G x)
    (hf : Flat (fun x => P.J x * F x)) (hg : Flat (fun x => P.J x * G x)) :
    Flat (fun x => P.J x * (F x + G x)) :=
  (hf.add hg).mono fun x => by
    have hJ : 0 < P.J x := mul_pos (mul_pos P.pm (phi_pos x)) (P.rpos x)
    rw [abs_of_nonneg (mul_nonneg hJ.le (add_nonneg (hu x) (hv x))),mul_add]
    
def Z (x : ℝ) := P.d*((N.rem (P.d-x))^2-(M.rem x)^2) -
  (x-P.d*P.r x)*(M.rem x-N.rem (P.d-x))^2

theorem residual_flat : Flat (fun x => P.J x * P.Z M N x) := by
  let F := fun x => M.rem x ^ 2
  let G := fun x => N.rem (P.d-x) ^ 2
  have hf : Flat (fun x => P.J x * F x) := by
    have h := P.mr _ (M.flat.scale P.m)
    convert h using 1; ext; unfold F J;ring
  have hg : Flat (fun x => P.J x * G x) := by
    have h := P.ms _ ((N.flat.reverse P.d).scale P.n)
    convert h using 1
    ext x
    unfold G J
    rw [← P.ps,← mul_assoc P.n,← P.pr]
    ring
  have hs := P.J_total (fun x => sq_nonneg _) (fun x => sq_nonneg _) hf hg
  have h₀ : Flat (fun x => P.J x * (G x - F x)) := by
    apply hs.mono
    intro x
    have hp : 0 ≤ P.J x := (mul_pos (mul_pos P.pm (phi_pos x)) (P.rpos x)).le
    rw [abs_mul,abs_of_nonneg hp]
    apply mul_le_mul_of_nonneg_left _ hp
    unfold F G
    exact abs_le.mpr ⟨by linarith [sq_nonneg (N.rem (P.d-x))],by linarith [sq_nonneg (M.rem x)]⟩
  have h₁ : Flat (fun x => P.J x*(M.rem x-N.rem (P.d-x))^2) := by
    apply (hs.scale 2).mono
    intro x
    have hp : 0 ≤ P.J x := (mul_pos (mul_pos P.pm (phi_pos x)) (P.rpos x)).le
    rw [abs_of_nonneg (mul_nonneg hp (sq_nonneg _)),mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hp
    linarith only [sq_nonneg (M.rem x+N.rem (P.d-x))]
  have h₂ := (((Mod.const P.d).mul P.mr).sub Mod.id) _ h₁
  convert (h₀.scale P.d).add h₂ using 1
  ext x; unfold Z F G; ring

def energy := P.m*M.ν^2+P.n*N.ν^2
def tail (x : ℝ) := P.left M.rem M.velR x + P.right N.rem N.velR x

theorem tail_bound : Bound (fun x => P.p x * (P.tail M N x)^2)
    (Law.omega (P.d^2/4) * P.energy M N) := by
  have hp := show 0 ≤ P.d^2/4 by positivity
  have ha := (M.square_bound hp).scale P.pm.le
  have hb := ((N.square_bound hp).reverse P.d).scale P.pn.le
  have hh := ha.add hb
  rw [show P.m*(Law.omega (P.d^2/4)*M.ν^2) + P.n*(Law.omega (P.d^2/4)*N.ν^2) =
      Law.omega (P.d^2/4)*P.energy M N by unfold energy;ring] at hh
  apply hh.shift (P.residual_flat M N).vanish
  intro x
  have hg : HasDerivAt (fun y => N.rem (P.d-y)) (-N.velR (P.d-x)) x :=
    ((N.diff_rem (P.d-x)).comp x ((hasDerivAt_id' x).const_sub P.d)).congr_deriv (by ring)
  have hf := M.diff_rem x
  have hz := (((hg.pow 2).sub (hf.pow 2)).const_mul P.d).sub
    ((((hasDerivAt_id' x).sub ((P.dr x).const_mul P.d))).mul ((hf.sub hg).pow 2))
  refine ⟨_,(P.dJ x).mul hz,?_⟩
  simp only [Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,
    pow_one,J,Z,tail,left,right,aR]
  rw [← mul_assoc P.m,← mul_assoc P.n,← P.ps,←P.pr]
  unfold s
  exact (loss_alg (P.p x) (P.r x) P.d x (M.rem x) (N.rem (P.d-x)) (M.velR x) (N.velR (P.d-x)) (P.pos x) (P.rpos x) (P.rle x) P.lo).trans (le_of_eq (by ring))

#print axioms tail_bound
end Pair
end AppendixE.Fit
