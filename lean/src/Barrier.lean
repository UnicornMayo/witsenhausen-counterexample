import Endpoints
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Appendix D.2. The differential comparison at arbitrary displacement,
including both polynomial tests, conditional on the risk curvature floors. -/

open Set
namespace Contact
noncomputable section

structure Curvature (f fp fpp : ℝ → ℝ) (l c x : ℝ) : Prop where
  d (y : ℝ) : HasDerivAt f (fp y) y
  dd (y : ℝ) : HasDerivAt fp (fpp y) y
  pos (y : ℝ) : y ∈ Icc 0 x → 0 ≤ f y
  lower (y : ℝ) : y ∈ Icc 0 x → c ≤ fpp y + l*f y

structure Test (g gp gpp G : ℝ → ℝ) (l x : ℝ) : Prop where
  d (y : ℝ) : HasDerivAt g (gp y) y
  dd (y : ℝ) : HasDerivAt gp (gpp y) y
  primitive (y : ℝ) : HasDerivAt G (g y) y
  pos (y : ℝ) : y ∈ Icc 0 x → 0 ≤ g y
  upper (y : ℝ) : y ∈ Icc 0 x → gpp y + l*g y ≤ 0

theorem wronskian {f fp fpp g gp gpp G : ℝ → ℝ} {l c x : ℝ}
    (hx : 0 ≤ x) (hf : Curvature f fp fpp l c x) (hg : Test g gp gpp G l x) :
    g 0*fp 0-gp 0*f 0-c*G 0 ≤ g x*fp x-gp x*f x-c*G x := by
  let W := fun y => g y*fp y-gp y*f y-c*G y
  have hw (y : ℝ) : HasDerivAt W (g y*(fpp y-c)-gpp y*f y) y := by
    have e := (((hg.d y).mul (hf.dd y)).sub ((hg.dd y).mul (hf.d y))).sub
      ((hg.primitive y).const_mul c)
    exact e.congr_deriv (by ring)
  have hm : MonotoneOn W (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y _ => (hw y).continuousAt.continuousWithinAt
    · exact fun y _ => (hw y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hw y).deriv]
      have he := interior_subset hy
      linarith only [mul_le_mul_of_nonneg_left (hf.lower y he) (hg.pos y he),
        mul_nonpos_of_nonpos_of_nonneg (hg.upper y he) (hf.pos y he)]
  exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

theorem long_barrier {x : ℝ} (hu : x ≤ 2/5) : Test A Ap App AI 2 x := by
  constructor
  · intro y
    have h := hasDerivAt_id' y
    have d := ((hasDerivAt_const y (1 : ℝ)).sub (h.pow 2)).add
      (((h.pow 4).const_mul 4).div_const 25)
    exact d.congr_deriv (by norm_num [Ap]; ring)
  · intro y
    have h := hasDerivAt_id' y
    have d := (h.const_mul (-2)).add (((h.pow 3).const_mul 16).div_const 25)
    exact d.congr_deriv (by norm_num [App]; ring)
  · intro y
    have h := hasDerivAt_id' y
    have d := (h.sub ((h.pow 3).div_const 3)).add (((h.pow 5).const_mul 4).div_const 125)
    exact d.congr_deriv (by norm_num [A]; ring)
  · intro y hy
    exact le_trans (by norm_num) (long_test hy.1 (hy.2.trans hu)).1.le
  · intro y hy
    exact (long_test hy.1 (hy.2.trans hu)).2.2.1

theorem short_barrier {x : ℝ} (hu : x ≤ 59/100) : Test B Bp Bpp BI 3 x := by
  constructor
  · intro y
    have h := hasDerivAt_id' y
    have d := (h.sub ((h.pow 3).div_const 2)).add (((h.pow 5).const_mul 7).div_const 100)
    exact d.congr_deriv (by norm_num [Bp]; ring)
  · intro y
    have h := hasDerivAt_id' y
    have d := ((hasDerivAt_const y (1 : ℝ)).sub (((h.pow 2).const_mul 3).div_const 2)).add
      (((h.pow 4).const_mul 35).div_const 100)
    exact d.congr_deriv (by norm_num [Bpp]; ring)
  · intro y
    have h := hasDerivAt_id' y
    have d := (((h.pow 2).div_const 2).sub ((h.pow 4).div_const 8)).add
      (((h.pow 6).const_mul 7).div_const 600)
    exact d.congr_deriv (by norm_num [B]; ring)
  · intro y hy
    exact (short_test hy.1 (hy.2.trans hu)).1
  · intro y hy
    exact (short_test hy.1 (hy.2.trans hu)).2.2
/-- The two bounds from a state radius at most 4.4. -/
def Near (t v z : ℝ) : Prop :=
  v ≤ 17/100+t*(44/5-t)/25 ∧ z ≤ 352/1000-2*t/25

/-- The bounds from testing the other action at d and the mixture with mean t. -/
def Far (t v z d : ℝ) : Prop :=
  t < d ∧ v ≤ 17/100+t*(d-t)/25 ∧ z ≤ (d-t)/25-(v-17/100)/(d-t)

theorem long_transfer {x v z : ℝ} (hl : 0 ≤ x) (hu : x ≤ 2/5)
    (hc : Near (11/10+x) v z ∨
      (17/100 ≤ v ∧ ∃ d, d ≤ 403/50 ∧ Far (11/10+x) v z d)) :
    A x*z-Ap x*v-62/100*AI x < 4224/10000 := by
  obtain ⟨ha,hp,_,hi,he⟩ := long_test hl hu
  have ha' : 0 ≤ A x := by linarith
  have low (w h : ℝ) (hh : h ≤ 403/50-(11/10+x)) (hw : w ≤ h/25) :
      A x*w-Ap x*(17/100)-62/100*AI x < 4224/10000 := by
    have h1 : A x ≤ 1 := by
      unfold A
      have h2 := pow_le_pow_left₀ hl hu 2
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg x)]
    linarith only [hi,h1, mul_le_mul_of_nonneg_left
      (show w ≤ 7/25 by linarith) ha']
  have high {u w : ℝ} (h : Near (11/10+x) u w) :
      A x*w-Ap x*u-62/100*AI x < 4224/10000 := by
    unfold long at he
    linarith only [he,mul_le_mul_of_nonneg_left h.2 ha',
      mul_le_mul_of_nonpos_left h.1 hp]
  rcases hc with h|⟨hv,d,hd,hfd,hv',hz⟩
  · exact high h
  let t := 11/10+x
  let r := d-t
  let η := (v-17/100)/r
  have ht : 0 ≤ t := by unfold t; linarith
  have hr : 0 < r := sub_pos.mpr hfd
  have h0 : 0 ≤ η := div_nonneg (sub_nonneg.mpr hv) hr.le
  have h1 : η ≤ t/25 := (div_le_iff₀ hr).mpr (by unfold r t; linarith)
  have hvη : v = 17/100 + η*r := by unfold η; rw [div_mul_cancel₀ _ hr.ne']; ring
  change z ≤ r/25-η at hz
  rcases le_total (-A x-Ap x*r) 0 with hc|hc
  · linarith only [low (r/25) r (by unfold r t; linarith) le_rfl,
      mul_le_mul_of_nonneg_left hz ha', mul_nonpos_of_nonpos_of_nonneg hc h0,
      congrArg (fun a => Ap x*a) hvη]
  have hnear : Near (11/10+x) (17/100+t*r/25) (r/25-t/25) := by
    change Near t _ _
    unfold Near
    constructor
    · linarith [mul_le_mul_of_nonneg_left (show r ≤ 44/5-t by unfold r; linarith) ht]
    · unfold r; linarith
  linarith only [high hnear, mul_le_mul_of_nonneg_left hz ha',
    mul_le_mul_of_nonneg_left h1 hc, congrArg (fun a => Ap x*a) hvη]

/-- Here f is the risk translated to displacement 1.10. -/
theorem long_excluded {x : ℝ} {f fp fpp : ℝ → ℝ} (hl : 0 ≤ x) (hu : x ≤ 2/5)
    (hf : Curvature f fp fpp 2 (62/100) x) (h0 : 4226/10000 < fp 0)
    (hc : Near (11/10+x) (f x) (fp x) ∨
      (17/100 ≤ f x ∧ ∃ d, d ≤ 403/50 ∧ Far (11/10+x) (f x) (fp x) d)) : False := by
  have cmp := wronskian hl hf (long_barrier hu)
  have ha : A 0 = 1 := by norm_num [A]
  have hap : Ap 0 = 0 := by norm_num [Ap]
  have hai : AI 0 = 0 := by norm_num [AI]
  rw [ha,hap,hai] at cmp
  linarith only [cmp,h0,long_transfer hl hu hc]

theorem short_risk {x R b m : ℝ} {f fp fpp : ℝ → ℝ}
    (hl : 0 ≤ x) (hu : x ≤ 59/100)
    (hf : Curvature f fp fpp 3 (1031/1000) x) (h0 : f 0 ≤ 17/100)
    (hc : R ≤ f x → fp x ≤ b-m*x) (ht : short R b m x < -3/10000) :
    f x < R := by
  by_contra! bad
  have cmp := wronskian hl hf (short_barrier hu)
  have ha : B 0 = 0 := by norm_num [B]
  have hap : Bp 0 = 1 := by norm_num [Bp]
  have hai : BI 0 = 0 := by norm_num [BI]
  rw [ha,hap,hai] at cmp
  obtain ⟨hb,hbp,_⟩ := short_test hl hu
  unfold short at ht
  linarith only [cmp,ht,h0,mul_le_mul_of_nonneg_left (hc bad) hb,
    mul_le_mul_of_nonneg_left bad (show 0 ≤ Bp x by linarith)]

theorem short_contact {x : ℝ} {f fp fpp : ℝ → ℝ} (hl : 0 ≤ x) (hu : x ≤ 59/100)
    (hf : Curvature f fp fpp 3 (1031/1000) x) (h0 : f 0 ≤ 17/100)
    (hc : Near x (f x) (fp x) ∨ ∃ d, d ≤ 403/50 ∧ Far x (f x) (fp x) d) :
    f x < 300/1000 := by
  apply short_risk hl hu hf h0 _ (risk_300 hl hu)
  intro hv
  rcases hc with h|⟨d,hd,hfd,_,hz⟩
  · linarith only [h.2]
  · linarith [div_nonneg (show 0 ≤ f x-17/100 by linarith) (sub_nonneg.mpr hfd.le)]

theorem short_competitor {x d : ℝ} {f fp fpp : ℝ → ℝ} (hl : 0 ≤ x) (hu : x ≤ 59/100)
    (hf : Curvature f fp fpp 3 (1031/1000) x) (h0 : f 0 ≤ 17/100)
    (hd : d ≤ 77/10) (hc : Far x (f x) (fp x) d) :
    f x < 270/1000 := by
  apply short_risk hl hu hf h0 _ (risk_270 hl hu)
  intro hv
  obtain ⟨hfd,_,hz⟩ := hc
  have hh : 12/1000 ≤ (f x-17/100)/(d-x) := (le_div_iff₀ (sub_pos.mpr hfd)).mpr (by linarith)
  linarith

end
end Contact
