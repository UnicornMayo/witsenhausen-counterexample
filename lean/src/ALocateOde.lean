import ALocateCos
/-! A directed risk comparison by monotonicity of the Wronskian. -/
noncomputable section
namespace AppendixA.Locate
open Real Set
set_option maxHeartbeats 1400000

variable {e d dd : ℝ → ℝ}
variable {m s : ℝ}

theorem oriented (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hm : d m = 0) {c l : ℝ} (hcurv : ∀ x, c-l*e x ≤ dd x) (s : ℝ) :
    ∃ E D G : ℝ → ℝ, (∀ x, HasDerivAt E (D x) x) ∧ (∀ x, HasDerivAt D (G x) x) ∧
    D 0 = 0 ∧ E 0 = e m ∧ E |s-m| = e s ∧ (D |s-m|)^2 = (d s)^2 ∧
    (∀ x, c-l*E x ≤ G x) := by
  obtain ⟨σ,hσ,h⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ m+σ*|s-m| = s := by
    rcases le_total m s with ha|ha
    · refine ⟨1,by norm_num,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr ha)]; ring
    · refine ⟨-1,by norm_num,?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr ha)]; ring
  let f := fun x : ℝ => m+σ*x
  have hf (x : ℝ) : HasDerivAt f σ x := by
    convert! ((hasDerivAt_id' x).const_mul σ).const_add m using 1
    ring
  refine ⟨e ∘ f,fun x => d (f x)*σ,dd ∘ f,fun x => (he _).comp x (hf x),
    ?_,?_,?_,?_,?_,fun x => hcurv (f x)⟩
  · intro x
    convert! ((hd _).comp x (hf x)).mul_const σ using 1
    rw [mul_assoc,← sq,hσ,mul_one]; rfl
  · simp [f,hm]
  · simp [f]
  · simp [f,h]
  · simp only [f,h,mul_pow,hσ,mul_one]

variable {α w u : ℝ}

lemma test (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hcurv : ∀ x, w^2*(α-e x) ≤ dd x) (hu : 0 ≤ u) {ψ η : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt ψ (η x) x) (hg : ∀ x, HasDerivAt η (-w^2 * ψ x) x)
    (hs : ∀ x, 0 ≤ x → x ≤ u → 0 ≤ ψ x) :
    ψ 0*d 0 - η 0*(e 0-α) ≤ ψ u*d u - η u*(e u-α) := by
  have hmono : MonotoneOn (fun x => ψ x*d x - η x*(e x-α)) (Icc 0 u) := by
    apply mono0 (g:=fun x => ψ x*(dd x-w^2*(α-e x)))
    · intro x
      convert! ((hf x).mul (hd x)).sub ((hg x).mul ((he x).sub_const α)) using 1
      ring
    · exact fun x hx hx' => mul_nonneg (hs x hx hx') (sub_nonneg.mpr (hcurv x))
  exact hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu

lemma phase (w u x : ℝ) :
    HasDerivAt (fun y => w*(u-y)) (-w) x := by
  convert! ((hasDerivAt_id' x).const_sub u).const_mul w using 1
  ring

theorem forward (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (h0 : d 0 = 0) (hcurv : ∀ x, w^2*(α-e x) ≤ dd x)
    (hw : 0 < w) (hu : 0 ≤ u) (hp : w*u ≤ π) :
    α-(α-e 0)*cos (w*u) ≤ e u := by
  have hf := fun x => (phase w u x).sin
  have hg : ∀ x, HasDerivAt (fun y => cos (w*(u-y)) * (-w))
      (-w^2 * sin (w*(u-x))) x := by
    intro x
    convert! (phase w u x).cos.mul_const (-w) using 1
    ring
  have hs (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ u) : 0 ≤ sin (w*(u-x)) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hw.le (by linarith))
      (by linarith only [hp,mul_nonneg hw.le hx])
  have hc := test he hd hcurv hu hf hg hs
  simp only [sub_zero,h0,mul_zero,sub_self,cos_zero,sin_zero] at hc
  apply le_of_mul_le_mul_left _ hw
  linarith only [hc]

theorem slope (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (h0 : d 0 = 0) (hcurv : ∀ x, w^2*(α-e x) ≤ dd x)
    (hw : 0 < w) (hu : 0 ≤ u) (hp : w*u ≤ π/2) :
    w*(α-e 0)*sin (w*u) ≤ d u := by
  have hf := fun x => (phase w u x).cos
  have hg : ∀ x, HasDerivAt (fun y => -sin (w*(u-y)) * (-w))
      (-w^2 * cos (w*(u-x))) x := by
    intro x
    convert! (phase w u x).sin.neg.mul_const (-w) using 1
    ring
  have hs (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ u) : 0 ≤ cos (w*(u-x)) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith only [pi_pos,mul_nonneg hw.le (sub_nonneg.mpr hx')])
      (by linarith only [hp,mul_nonneg hw.le hx])
  have hc := test he hd hcurv hu hf hg hs
  simp only [sub_zero,h0,mul_zero,sub_self,cos_zero,sin_zero] at hc
  linarith only [hc]

theorem backward (he : ∀ x, HasDerivAt e (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hcurv : ∀ x, w^2*(α-e x) ≤ dd x)
    (hw : 0 < w) (hu : 0 ≤ u) (hp : w*u ≤ π) :
    α-e 0 ≤ (α-e u)*cos (w*u) + d u*sin (w*u)/w := by
  have hf : ∀ x, HasDerivAt (fun y => sin (w*y)) (cos (w*x)*w) x := by
    intro x
    convert! ((hasDerivAt_id' x).const_mul w).sin using 1
    ring
  have hg : ∀ x, HasDerivAt (fun y => cos (w*y)*w) (-w^2 * sin (w*x)) x := by
    intro x
    convert! (((hasDerivAt_id' x).const_mul w).cos.mul_const w) using 1
    ring
  have hs (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ u) : 0 ≤ sin (w*x) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hw.le hx)
      ((mul_le_mul_of_nonneg_left hx' hw.le).trans hp)
  have hc := test he hd hcurv hu hf hg hs
  simp only [mul_zero,sin_zero,cos_zero] at hc
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ hw]
  linarith only [hc]

#print axioms oriented
#print axioms forward
#print axioms slope
#print axioms backward
end AppendixA.Locate
