import BGaussian

/-! A trial with two Gaussian components proves a weighted binary lower bound
on a whole interval of spacings. Each entry of the dual quadratic form is
an exponential of an affine function of the squared spacing, even after
multiplication by exp (−αd²). Thus the two endpoint tests suffice. -/
noncomputable section
namespace AppendixB.Trial
open Real MeasureTheory Set AppendixA
set_option maxHeartbeats 1800000

def denom (w : ℝ → ℝ) (d y : ℝ) := (w y * phi y)⁻¹ + (phi (y-d))⁻¹

structure Weight (w : ℝ → ℝ) (a c : ℝ) : Prop where
  ha : 0 ≤ a
  hc : 0 ≤ c
  pos : ∀ y, 0 < w y
  meas : Measurable w
  repr : ∀ y, (w y)⁻¹ = a + c*exp (5-y^2)

theorem equal : Weight (fun _ => 1) 1 0 :=
  ⟨by norm_num,le_rfl,fun _ => by norm_num,measurable_const,fun _ => by simp⟩

theorem weighted : Weight (fun y => 6*mask y) (1/6) (1/6) := by
  refine ⟨by norm_num,by norm_num,fun _ => by unfold mask; positivity,
    by unfold mask; fun_prop,?_⟩
  intro y
  unfold mask
  rw [mul_inv_rev,one_div,inv_inv]
  ring

variable {w : ℝ → ℝ} {a c : ℝ}

theorem Weight.form (hw : Weight w a c) (d y : ℝ) :
    denom w d y = boost 1 1 0 d y + a*boost 1 0 0 d y + c*boost (-1) 0 5 d y := by
  unfold denom
  rw [mul_inv_rev,hw.repr]
  have he (x : ℝ) : (phi x)⁻¹ = √(2*π)*exp (x^2/2) := by
    rw [phi,inv_div,div_eq_mul_inv,← exp_neg,neg_div,neg_neg]
  rw [he,he,show √(2*π)*exp (y^2/2)*(a+c*exp (5-y^2)) =
    a*(√(2*π)*exp (y^2/2)) + c*(√(2*π)*(exp (y^2/2)*exp (5-y^2))) by ring,
    ← exp_add,show y^2/2+(5-y^2) = 5+(-1/2)*(y-0*d)^2 by ring]
  unfold boost
  simp only [zero_add,zero_mul,one_mul,sub_zero,one_div,inv_mul_eq_div]
  ring

def block (a c q u r v α x : ℝ) :=
  entry q u r v 1 1 0 α x + a*entry q u r v 1 0 0 α x + c*entry q u r v (-1) 0 5 α x

theorem block_eval (hw : Weight w a c) {q r : ℝ} (h : 1 < q+r) (u v d : ℝ) :
    Evaluates (fun y => atom q u d y * atom r v d y * denom w d y)
      (block a c q u r v 0 (d^2)) := by
  have hx : 0 < q+r-1 := by linarith
  have hy : 0 < q+r-(-1) := by linarith
  refine (((entry_eval hx u v 1 0 d).add ((entry_eval hx u v 0 0 d).scale a)).add
    ((entry_eval hy u v 0 5 d).scale c)).congr ?_
  intro y
  rw [hw.form]
  ring

theorem block_convex (hw : Weight w a c) (q u r v α : ℝ) :
    ConvexOn ℝ univ (block a c q u r v α) :=
  ((entry_convex q u r v 1 1 0 α).add
    ((entry_convex q u r v 1 0 0 α).smul hw.ha)).add
    ((entry_convex q u r v (-1) 0 5 α).smul hw.hc)

theorem block_scale (a c q u r v α x : ℝ) :
    block a c q u r v α x = exp (-(α*x))*block a c q u r v 0 x := by
  unfold block
  rw [entry_scale q u r v 1 1 0 α,entry_scale q u r v 1 0 0 α,
    entry_scale q u r v (-1) 0 5 α]
  ring

structure Test where
  q : ℝ
  u : ℝ
  r : ℝ
  v : ℝ
  p : ℝ

def Good (t : Test) := 1/2 < t.q ∧ 1/2 < t.r ∧ 0 ≤ t.p

def f (t : Test) (d y : ℝ) := t.p*atom t.q t.u d y + atom t.r t.v d y
def mass (t : Test) := t.p*(1/√t.q) + 1/√t.r
def form (a c : ℝ) (t : Test) (α x : ℝ) :=
  t.p^2 * block a c t.q t.u t.q t.u α x +
  (2*t.p) * block a c t.q t.u t.r t.v α x +
  block a c t.r t.v t.r t.v α x

theorem mass_pos {t : Test} (ht : Good t) : 0 < mass t := by
  obtain ⟨hq,hr,hp⟩ := ht
  have h : 0 < t.r := by linarith
  unfold mass
  positivity

theorem mass_eval {t : Test} (ht : Good t) (d : ℝ) : Evaluates (f t d) (mass t) :=
  ((atom_eval (show 0 < t.q by linarith [ht.1]) t.u d).scale t.p).add
    (atom_eval (show 0 < t.r by linarith [ht.2.1]) t.v d)

theorem form_eval (hw : Weight w a c) {t : Test} (ht : Good t) (d : ℝ) :
    Evaluates (fun y => (f t d y)^2*denom w d y) (form a c t 0 (d^2)) := by
  obtain ⟨hq,hr,_⟩ := ht
  refine ((((block_eval hw (show 1 < t.q+t.q by linarith) t.u t.u d).scale (t.p^2)).add
    ((block_eval hw (show 1 < t.q+t.r by linarith) t.u t.v d).scale (2*t.p))).add
    (block_eval hw (show 1 < t.r+t.r by linarith) t.v t.v d)).congr ?_
  intro y
  unfold f
  ring

theorem form_convex (hw : Weight w a c) {t : Test} (ht : Good t) (α : ℝ) :
    ConvexOn ℝ univ (form a c t α) :=
  (((block_convex hw t.q t.u t.q t.u α).smul (sq_nonneg t.p)).add
    ((block_convex hw t.q t.u t.r t.v α).smul (mul_nonneg (by norm_num) ht.2.2))).add
    (block_convex hw t.r t.v t.r t.v α)

theorem form_scale (a c : ℝ) (t : Test) (α x : ℝ) :
    form a c t α x = exp (-(α*x))*form a c t 0 x := by
  unfold form
  rw [block_scale a c t.q t.u t.q t.u α,block_scale a c t.q t.u t.r t.v α,
    block_scale a c t.r t.v t.r t.v α]
  ring

theorem dual (hw : Weight w a c) {t : Test} (ht : Good t) (d i j : ℝ) :
    2*i*j*d*mass t ≤ i^2 * pair w d + j^2 * form a c t 0 (d^2) := by
  have h0 := (mass_eval ht d).scale (2*i*j*d)
  have h1 : Evaluates (fun y => d^2/denom w d y) (pair w d) := ⟨pair_int hw.pos hw.meas d,rfl⟩
  have h2 := (h1.scale (i^2)).add ((form_eval hw ht d).scale (j^2))
  rw [← h0.value,← h2.value]
  apply integral_mono h0.integ h2.integ
  intro y
  have hp : 0 < denom w d y :=
    add_pos (inv_pos.mpr (mul_pos (hw.pos y) (phi_pos _))) (inv_pos.mpr (phi_pos _))
  field_simp
  linarith only [sq_nonneg (i*d-j*f t d y*denom w d y)]

theorem lower (hw : Weight w a c) {t : Test} (ht : Good t) {d α M : ℝ}
    (hm : 0 < M) (hb : form a c t α (d^2) ≤ M*mass t^2) :
    d^2 * exp (-(α*d^2)) / M ≤ pair w d := by
  rw [form_scale] at hb
  have hd := dual hw ht d (M*mass t) (d*exp (-(α*d^2)))
  have hc := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ d^2 * exp (-(α*d^2)))
  rw [div_le_iff₀ hm]
  apply le_of_mul_le_mul_left _ (mul_pos hm (pow_pos (mass_pos ht) 2))
  linarith only [hd,hc]

theorem endpoint (hw : Weight w a c) {t : Test} (ht : Good t) {l r d α M : ℝ}
    (hm : 0 < M) (h₀ : 0 ≤ l) (hl : l ≤ |d|) (hr : |d| ≤ r)
    (h1 : form a c t α (l^2) ≤ M*mass t^2) (h2 : form a c t α (r^2) ≤ M*mass t^2) :
    |d|^2 * exp (-(α*|d|^2)) / M ≤ pair w d := by
  rw [sq_abs]
  apply lower hw ht hm
  refine le_trans ((form_convex hw ht α).le_max_of_mem_Icc (mem_univ _) (mem_univ _) ?_)
    (max_le h1 h2)
  rw [← sq_abs d]
  exact ⟨pow_le_pow_left₀ h₀ hl 2,pow_le_pow_left₀ (abs_nonneg d) hr 2⟩

#print axioms endpoint
end AppendixB.Trial
