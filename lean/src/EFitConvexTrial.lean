import EFitTrial

/-! Four trial tests control a rectangle. The two Gaussian widths stay
fixed. The trial center is interpolated, allowing a different choice
at each corner. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set MeasureTheory
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200

theorem quad {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a+b=1)
    (hc : 0 ≤ c) (x y u v : ℝ) :
    exp (a*u+b*v+c*(a*x+b*y)^2) ≤ a*exp (u+c*x^2)+b*exp (v+c*y^2) := by
  have hj := convexOn_exp.2 (mem_univ (u+c*x^2)) (mem_univ (v+c*y^2)) ha hb hu
  simp only [smul_eq_mul] at hj
  refine le_trans (exp_le_exp.mpr ?_) hj
  rw [show a=1-b by linarith] at ha ⊢
  linarith only [mul_nonneg hc (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y)))]

theorem qpoint {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a+b=1)
    (hc : 0 ≤ c) (t T L K x y u v : ℝ) :
    point c (a*t+b*T) (a*L+b*K) (a*x+b*y) (a*u+b*v) ≤
      a*point c t L x u+b*point c T K y v := by
  have hh := quad ha hb hu hc (x-t) (y-T) u v
  have hg := quad ha hb hu hc x y (u-L) (v-K)
  unfold point
  rw [show a*x+b*y-(a*t+b*T)=a*(x-t)+b*(y-T) by ring,
    show a*u+b*v+c*(a*x+b*y)^2-(a*L+b*K)=a*(u-L)+b*(v-K)+c*(a*x+b*y)^2 by ring,
    show u+c*x^2-L=u-L+c*x^2 by ring,show v+c*y^2-K=v-K+c*y^2 by ring]
  linarith only [hh,hg]

def Row (B : Mix) (A K T k t L u : ℝ) :=
  ∃ x : ℝ, A*B.eval t L x u ≤ k*K^2*T*(2*t-T)

def Pass (B : Mix) (A K T k δ l m h s : ℝ) :=
  Row B A K T k (h+δ-s) (l*h+m) (k*s-1)

variable {B : Mix} {A K T k δ l m h s t L u t' L' u' : ℝ}

theorem Row.mix (hv : Valid B) (hA : 0 ≤ A) (hx : Row B A K T k t L u)
    (hy : Row B A K T k t' L' u') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a+b=1) :
    Row B A K T k (a*t+b*t') (a*L+b*L') (a*u+b*u') := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hv.signs
  have hp : B.eval (a*t+b*t') (a*L+b*L') (a*x+b*y) (a*u+b*u') ≤
      a*B.eval t L x u+b*B.eval t' L' y u' := by
    unfold Mix.eval
    linarith only [mul_le_mul_of_nonneg_left (qpoint ha hb hu h₁ t t' L L' x y u u') h₄,
      mul_le_mul_of_nonneg_left (qpoint ha hb hu h₂ t t' L L' x y u u') h₅,
      mul_le_mul_of_nonneg_left (qpoint ha hb hu h₃ t t' L L' x y u u') h₆]
  refine ⟨a*x+b*y,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hp hA,mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hy hb,congrArg (fun x => k*K^2*T^2*x) hu]

theorem pass_interp (hv : Valid B) (hA : 0 ≤ A) {h' s' : ℝ}
    (hx : Pass B A K T k δ l m h s) (hy : Pass B A K T k δ l m h' s') {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a+b=1) :
    Pass B A K T k δ l m (a*h+b*h') (a*s+b*s') := by
  have hh := Row.mix hv hA hx hy ha hb hu
  rw [show a=1-b by linarith] at hh ⊢
  unfold Pass
  convert hh using 1 <;> ring

theorem segment {P : ℝ → Prop} {x y u : ℝ} (h : u ∈ Icc x y) (hx : P x) (_hy : P y)
    (hc : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 → P (a*x+b*y)) : P u := by
  rcases (h.1.trans h.2).eq_or_lt with he|he
  · rwa [show u=x by linarith [h.1,h.2]]
  have hp := sub_pos.mpr he
  have hh := hc ((y-u)/(y-x)) ((u-x)/(y-x))
    (div_nonneg (sub_nonneg.mpr h.2) hp.le) (div_nonneg (sub_nonneg.mpr h.1) hp.le)
    (by field_simp;ring)
  rwa [show (y-u)/(y-x)*x+(u-x)/(y-x)*y=u by field_simp;ring] at hh

theorem box (hv : Valid B) (hA : 0 ≤ A) {h₀ h₁ s₀ s₁ : ℝ}
    (hh : h ∈ Icc h₀ h₁) (hs : s ∈ Icc s₀ s₁)
    (h₁₁ : Pass B A K T k δ l m h₀ s₀)
    (h₁₂ : Pass B A K T k δ l m h₀ s₁)
    (h₂₁ : Pass B A K T k δ l m h₁ s₀)
    (h₂₂ : Pass B A K T k δ l m h₁ s₁) : Pass B A K T k δ l m h s := by
  have hi (H : ℝ) (ha : Pass B A K T k δ l m H s₀) (hb : Pass B A K T k δ l m H s₁) :
      Pass B A K T k δ l m H s := by
    apply segment hs ha hb
    intro a b h₁ h₂ h₃
    have hp := pass_interp hv hA ha hb h₁ h₂ h₃
    rwa [←add_mul,h₃,one_mul] at hp
  have ha := hi h₀ h₁₁ h₁₂
  have hb := hi h₁ h₂₁ h₂₂
  apply segment (P:=fun H => Pass B A K T k δ l m H s) hh ha hb
  intro a b hp hq hu
  have hr := pass_interp hv hA ha hb hp hq hu
  rwa [←add_mul a b s,hu,one_mul] at hr

theorem value (hv : Valid B) (hp : Pass B A K T k δ l m h s)
    (hk : 0 < k) (_hs : 0 ≤ s) (ha : 0 ≤ A) (ht : 0 < h+δ-s) :
    A*s ≤ K^2 * End.binary (h+δ-s) (l*h+m) := by
  obtain ⟨x,hx⟩ := hp
  have hb : 0 ≤ End.binary (h+δ-s) (l*h+m) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun v => (End.Wpos _ _ v).le)
  have hq : k*s ≤ exp (k*s-1) := by linarith only [add_one_le_exp (k*s-1)]
  have h₁ := mul_le_mul_of_nonneg_left hq (sq_nonneg (h+δ-s))
  have h₂ := hv.bound _ (l*h+m) x (k*s-1) ht
  have h₃ : T*(2*(h+δ-s)-T) ≤ (h+δ-s)^2 := by linarith only [sq_nonneg (h+δ-s-T)]
  apply le_of_mul_le_mul_left _ (mul_pos hk (sq_pos_of_pos ht))
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₂) ha,
    mul_le_mul_of_nonneg_left hx hb,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg (mul_nonneg hk.le (sq_nonneg K)) hb)]

#print axioms box
#print axioms value
end AppendixE.Fit.GT
