import EFitCore
import EFitTransfer

noncomputable section
namespace AppendixE.Fit
open MeasureTheory Real AppendixA
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000

private theorem blend (a b c u v w z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : a+b+c=1) (hz : z = a*u+b*v+c*w) :
    z^2 ≤ a*u^2+b*v^2+c*w^2 := by
  linarith only [mul_nonneg ha (sq_nonneg (u-z)),mul_nonneg hb (sq_nonneg (v-z)),
    mul_nonneg hc (sq_nonneg (w-z)),congrArg (fun x => x*z) hz,
    congrArg (fun x => x*z^2) ht]

theorem triangle (M : Law) (p : ℝ → ℝ) (hp : ∀ x, 0 ≤ p x) (g : ℝ → ℝ → ℝ → ℝ)
    (b : ℝ) (h : ∀ t v, Vert t v → Bound (fun x => p x * (g t v x)^2) b)
    (hlin : ∀ x, ∃ u w z, ∀ t v, g t v x = u+t*w+v*z) :
    Bound (fun x => p x * (g M.t M.v x)^2) b := by
  let α := (a^2+M.v+2*a*M.t)/(4*a^2)
  let β := (a^2+M.v-2*a*M.t)/(4*a^2)
  let γ := (a^2-M.v)/(2*a^2)
  have ht := M.moments
  have h₁ : 0 ≤ α := div_nonneg (by linarith [sq_nonneg (a+M.t)]) (by unfold a; positivity)
  have h₂ : 0 ≤ β := div_nonneg (by linarith [sq_nonneg (a-M.t)]) (by unfold a; positivity)
  have h₃ : 0 ≤ γ := div_nonneg (by unfold a;linarith) (by unfold a; positivity)
  have h₄ : α+β+γ = 1 := by unfold α β γ a;ring
  have hh := (((h a (a^2) (Or.inl ⟨rfl,rfl⟩)).scale h₁).add
      ((h (-a) (a^2) (Or.inr (Or.inl ⟨rfl,rfl⟩))).scale h₂)).add
    ((h 0 (-(a^2)) (Or.inr (Or.inr ⟨rfl,rfl⟩))).scale h₃)
  apply hh.mono _ (by rw [←add_mul,←add_mul,h₄,one_mul])
  intro x
  obtain ⟨u,w,z,hg⟩ := hlin x
  have he : g M.t M.v x = α * g a (a^2) x + β * g (-a) (a^2) x + γ * g 0 (-(a^2)) x := by
    simp only [hg]; unfold α β γ a; ring
  have hi := mul_le_mul_of_nonneg_left (blend _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ he) (hp x)
  exact hi.trans (le_of_eq (by ring))

namespace Pair
variable (P : Pair) (M N : Law)
def poly (t v u w x : ℝ) :=
  M.ν*P.left (f t v) (fp t v) x + N.ν*P.right (f u w) (fp u w) x
def main (x : ℝ) := P.poly M N M.t M.v N.t N.v x

theorem quad {t v u w : ℝ} (ht : Vert t v) (hu : Vert u w) :
    Bound (fun x => P.p x * (P.poly M N t v u w x)^2)
      ((1.203+0.14*h P.d)*P.energy M N) := by
  have hb := (((P.one_left ht).scale (sq_nonneg M.ν)).add
    ((P.one_right hu).scale (sq_nonneg N.ν))).add
      ((P.mixed ht hu).scale (show 0 ≤ 2*M.ν*N.ν from mul_nonneg
        (mul_nonneg (by norm_num) M.pos) N.pos))
  apply hb.mono
  · intro x; unfold poly; exact le_of_eq (by ring)
  have hm := sq_sqrt P.pm.le
  have hn := sq_sqrt P.pn.le
  have hc : 0 ≤ cross P.d := by
    unfold cross cv; linarith [min_le_right P.d 7.34]
  have h₀ := mul_nonneg hc (sq_nonneg (√P.m*M.ν-√P.n*N.ν))
  have hh : diag P.d+cross P.d = 1.203+0.14*h P.d := by unfold diag dv cross cv; ring
  rw [←hh]
  unfold energy
  linarith only [h₀,congrArg (fun x => cross P.d*M.ν^2*x) hm,
    congrArg (fun x => cross P.d*N.ν^2*x) hn]

theorem max4 :
    Bound (fun x => P.p x * (P.main M N x)^2) ((1.203+0.14*h P.d)*P.energy M N) := by
  unfold main
  apply triangle M P.p (fun x => (P.pos x).le) (fun t v x => P.poly M N t v N.t N.v x)
  · intro t v ht
    apply triangle N P.p (fun x => (P.pos x).le) (P.poly M N t v) _ (fun _ _ hu => P.quad M N ht hu)
    intro x
    refine ⟨P.poly M N t v 0 0 x,P.poly M N t v 1 0 x-P.poly M N t v 0 0 x,
      P.poly M N t v 0 1 x-P.poly M N t v 0 0 x,?_⟩
    intro l r; unfold poly right f fp; ring
  intro x
  refine ⟨P.poly M N 0 0 N.t N.v x,P.poly M N 1 0 N.t N.v x-P.poly M N 0 0 N.t N.v x,
    P.poly M N 0 1 N.t N.v x-P.poly M N 0 0 N.t N.v x,?_⟩
  intro l r; unfold poly left f fp; ring

theorem numerical :
    1.01*(1.203+0.14*h P.d)+101*Law.omega (P.d^2/4) ≤
    0.9945*(1.234+0.15*h P.d) := by
  unfold h Law.omega tailK
  have hl := P.lo
  have hu := P.hi
  rcases le_total P.d 7.34 with ha|ha
  · rw [max_eq_left (sub_nonpos.mpr ha)]
    nlinarith
  rw [max_eq_right (sub_nonneg.mpr ha)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]

#print axioms max4
end Pair
end AppendixE.Fit
