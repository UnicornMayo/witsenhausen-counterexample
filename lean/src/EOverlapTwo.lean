import EOverlap

noncomputable section
namespace AppendixE.Rank.Overlap
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1600000
variable {m n p q t : ℝ} {f g : ℝ → ℝ}

def size (m n p q : ℝ) := 2*|p|/m + 2*|q|/n

theorem estimate (hf : Law f) (hg : Law g) (hm : 0 < m) (hn : 0 < n)
    (h1 : m/2 < m+p*t) (h2 : n/2 < n+q*t) (y : ℝ) :
    ‖hess f g m n p q t y‖ ≤ 2*size m n p q*major f g p q y := by
  have hf' := hf.pos y
  have hg' := hg.pos y
  have hm' : 0 < m+p*t := by linarith
  have hn' : 0 < n+q*t := by linarith
  have hu : |p| ≤ size m n p q * (m+p*t) := by
    have hz : |p| = (2*|p|/m)*(m/2) := by field_simp
    exact hz.le.trans (mul_le_mul (le_add_of_nonneg_right (by positivity :
      0 ≤ 2*|q|/n)) h1.le (by positivity) (by unfold size; positivity))
  have hv : |q| ≤ size m n p q * (n+q*t) := by
    have hz : |q| = (2*|q|/n)*(n/2) := by field_simp
    exact hz.le.trans (mul_le_mul (le_add_of_nonneg_left (by positivity :
      0 ≤ 2*|p|/m)) h2.le (by positivity) (by unfold size; positivity))
  have hh : major f g p q y ≤ size m n p q * (w f m p t y+w g n q t y) := by
    unfold major w
    rw [abs_mul,abs_mul,abs_of_pos hf',abs_of_pos hg']
    linarith only [mul_le_mul_of_nonneg_right hu hf'.le,mul_le_mul_of_nonneg_right hv hg'.le]
  have ha : 0 < w f m p t y := mul_pos hm' hf'
  have hb : 0 < w g n q t y := mul_pos hn' hg'
  apply (bound (u:=p*f y) (v:=q*g y) ha hb).2.2.trans
  rw [div_le_iff₀ (add_pos ha hb)]
  change 2*major f g p q y ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ major f g p q y by unfold major;positivity)]

def kappa (f g : ℝ → ℝ) (m n : ℝ) :=
  ∫ y, 2*((m*f y)*(n*g y))^2/(m*f y+n*g y)^3

theorem kappa_identity (hf : Law f) (hg : Law g) (hm : 0 < m) (hn : 0 < n) (p q : ℝ) :
    (∫ y, hess f g m n p q 0 y) = -kappa f g m n*(p/m-q/n)^2 := by
  unfold kappa
  rw [neg_mul,← integral_mul_const,← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hu := hf.pos y
  have hv := hg.pos y
  unfold hess w B₂
  simp only [mul_zero,add_zero]
  field_simp

theorem derivative (hf : Law f) (hg : Law g) (hm : 0 < m) (hn : 0 < n) (p q : ℝ) :
    Two (fun x => ∫ y, cost f g m n p q x y) 0 (∫ y, grad f g m n p q 0 y)
      (-kappa f g m n*(p/m-q/n)^2) := by
  let s : Set ℝ := {x | m/2 < m+p*x ∧ n/2 < n+q*x}
  have hs : s ∈ 𝓝 (0:ℝ) :=
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun x => m+p*x)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun x => n+q*x))).mem_nhds
      ⟨show m/2 < m+p*0 by linarith,show n/2 < n+q*0 by linarith⟩
  have hp (x : ℝ) (hx : x ∈ s) : 0 < m+p*x ∧ 0 < n+q*x :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hcf := hf.cont.measurable
  have hcg := hg.cont.measurable
  refine ⟨fun t => ∫ y, grad f g m n p q t y,?_,rfl,?_⟩
  · filter_upwards [hs] with x hx
    exact (first hf hg (hp x hx).1 (hp x hx).2).2
  have H (x : ℝ) : Measurable (grad f g m n p q x) := by unfold grad B₁ w;fun_prop
  have hi := (first hf hg (m:=m) (n:=n) (p:=p) (q:=q) (t:=0) (by simpa using hm) (by simpa using hn)).1
  have he : Measurable (hess f g m n p q 0) := by unfold hess B₂ w;fun_prop
  have hh (y x : ℝ) (hx : x ∈ s) : 0 < w f m p x y + w g n q x y :=
    add_pos (mul_pos (hp x hx).1 (hf.pos y)) (mul_pos (hp x hx).2 (hg.pos y))
  rw [← kappa_identity hf hg hm hn]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=grad f g m n p q)
    (F':=hess f g m n p q) hs (Eventually.of_forall fun x => (H x).aestronglyMeasurable) hi
    he.aestronglyMeasurable (Eventually.of_forall fun y x hx => estimate hf hg hm hn hx.1 hx.2 y)
    ((major_int hf hg p q).const_mul (2*size m n p q)) (Eventually.of_forall fun y x hx =>
      (diff (deriv_w f m p x y) (deriv_w g n q x y) (hh y x hx)).2)).2

#print axioms derivative
end AppendixE.Rank.Overlap
