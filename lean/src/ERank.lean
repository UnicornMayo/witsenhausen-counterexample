import ERankIdentity
import EOverlapTwo

/-! The directional Hessian of two moving groups, including the actual
atomic cost. The integrals in mass coordinates are represented by primitives.
Each primitive has a continuous first-order chain rule with equal mixed partials. -/
noncomputable section
namespace AppendixE.Rank
open Real MeasureTheory Filter Set Topology Overlap
set_option maxHeartbeats 2500000
set_option maxRecDepth 8500
variable {m n a b c : ℝ} {f g : ℝ → ℝ}

theorem kappa_pos (hf : Law f) (hg : Law g) (hm : 0 < m) (hn : 0 < n) :
    0 < kappa f g m n := by
  let v (y : ℝ) := 2*((m*f y)*(n*g y))^2/(m*f y+n*g y)^3
  have hp (y : ℝ) : 0 < v y := by
    have hx := hf.pos y
    have hy := hg.pos y
    unfold v; positivity
  have hu (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      2*(x*y)^2/(x+y)^3 ≤ 2*x := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [show 0 < x^4 + 3*x^3*y + 2*x^2*y^2 + x*y^3 by positivity]
  have h1 := hf.cont.measurable
  have h2 := hg.cont.measurable
  have hi : Integrable v := (hf.int.const_mul (2*m)).mono'
    (show Measurable v by unfold v; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_pos (hp y),mul_assoc]
      exact hu _ _ (mul_pos hm (hf.pos y)) (mul_pos hn (hg.pos y)))
  change 0 < ∫ y, v y
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi,
    Function.support_eq_univ (fun x => (hp x).ne')]
  simp

theorem Two.scale {F : ℝ → ℝ} {x d h : ℝ} (s : ℝ) (hv : Two F x d h) :
    Two (fun t => s * F t) x (s*d) (s*h) := by
  obtain ⟨u,hv,rfl,hu⟩ := hv
  exact ⟨fun t => s*u t,hv.mono fun _ h => h.const_mul s,rfl,hu.const_mul s⟩

def line (a p t : ℝ) := a+p*t
def ratio (m n u v t : ℝ) := log (line m u t) - log (line n v t)
theorem ratio_two (hm : 0 < m) (hn : 0 < n) (u v : ℝ) :
    Two (ratio m n u v) 0 (u/m-v/n) ((v/n)^2-(u/m)^2) := by
  have hu := (affine m u 0).log (by simpa using hm)
  have hv := (affine n v 0).log (by simpa using hn)
  apply (hu.sub hv).adjust
  · simp
  · simp; ring

def along (F G : Primitive) (f g : ℝ → ℝ) (d a b c p q s t : ℝ) :=
  let L := ratio (b-a) (c-b) (q-p) (s-q) t
  d^2*(∫ y, cost f g (b-a) (c-b) (q-p) (s-q) t y) +
    part F (line a p t) (line b q t) L + part G (line b q t) (line c s t) (-L)

def tilt (F G : Primitive) (a b c L κ p q s : ℝ) :=
  T (b-a) (c-b) p q s ((1-fbar F a b L κ-fbar G b c (-L) κ)/2)
    (centered F a b L κ a) (centered F a b L κ b)
    (centered G b c (-L) κ b) (centered G b c (-L) κ c)

def curvature (F G : Primitive) (a b c L κ p q s : ℝ) :=
  fixed F a b L p q + fixed G b c (-L) q s -
    2*κ*H (b-a) (c-b) p q s * tilt F G a b c L κ p q s

/-- E.6. The directional second derivative, for arbitrary velocities p,q,s.
A cost independent of the log ratio contributes its own fixed Hessian. -/
theorem rank_integral (F G : Primitive) (hf : Law f) (hg : Law g) {d : ℝ} (hd : 0 < d)
    (hm : 0 < b-a) (hn : 0 < c-b) (p q s : ℝ) :
    let L := log ((b-a)/(c-b))
    let κ := d^2*kappa f g (b-a) (c-b)
    HasDerivAt (deriv (along F G f g d a b c p q s))
      (curvature F G a b c L κ p q s) 0 := by
  let L := log ((b-a)/(c-b))
  let κ := d^2*kappa f g (b-a) (c-b)
  have hk : 0 < κ := mul_pos (by positivity) (kappa_pos hf hg hm hn)
  have hr := ratio_two hm hn (q-p) (s-q)
  have ha := varying F (affine a p 0) (affine b q 0) hr
  have hb := varying G (affine b q 0) (affine c s 0) hr.neg
  have h₀ := Two.scale (d^2) (derivative hf hg hm hn (q-p) (s-q))
  have h := (h₀.add ha).add hb
  have hr₀ : ratio (b-a) (c-b) (q-p) (s-q) 0 = L := by
    simp only [ratio,line,mul_zero,add_zero,L,Real.log_div hm.ne' hn.ne']
  have eq := rank_two F G (L:=L) (p:=p) (q:=q) (s:=s) hk.ne' hm hn rfl rfl
  dsimp only at eq
  apply h.second.congr_deriv
  simp only [mul_zero,add_zero,hr₀,curvature,tilt]
  unfold κ at eq
  linear_combination eq

#print axioms rank_integral
end AppendixE.Rank
