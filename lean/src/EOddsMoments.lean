import EOddsFactors

/-! The moment bounds used in the interval image, for the actual
Gaussian conditional distribution at every ordered triple of cuts. -/
noncomputable section
namespace AppendixE.Odds.Arc.Local
open Real MeasureTheory Set AppendixD End.Ref Intv
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

variable {a : Local} {p : Params}

theorem Regular.abs_t (h : a.Regular) : (∫ x, |a.t x| ∂a.law) ≤ 0.1 := by
  let _ := h.prob
  have hh : 0 ≤ ∫ x, a.t x^2-0.2*|a.t x|+0.01 ∂a.law :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith only [sq_nonneg (|a.t x|-0.1),sq_abs (a.t x)]
  have hi : Integrable (fun x => a.t x^2-0.2*|a.t x|) a.law := (h.mom_int 2).sub ((h.int a.t_cont).abs.const_mul _)
  rw [integral_add hi (integrable_const _),
    integral_sub (h.mom_int 2) ((h.int a.t_cont).abs.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  have ht := h.second
  unfold moment at ht
  linarith only [hh,ht]

theorem Regular.m₁ (h : a.Regular) : Hit N₁ a.coeff.A₁ := by
  have hm : |a.moment 1| ≤ 0.1 := by
    simp only [moment,pow_one]
    exact (abs_integral_le_integral_abs).trans h.abs_t
  norm_num [Hit,N₁,R.bin,val,Intv.D,coeff]
  constructor <;> linarith only [(abs_le.mp hm).1,(abs_le.mp hm).2]

theorem Regular.m₂ (h : a.Regular) : Hit N₂ a.coeff.A₂ := by
  have hi : 0 ≤ a.moment 2 := integral_nonneg fun x => sq_nonneg _
  norm_num [Hit,N₂,R.bin,val,Intv.D,coeff]
  exact ⟨hi,by linarith only [h.second]⟩

theorem Regular.m₃ (h : a.Regular) (hs : Shape a p) :
    ∃ z, Hit p.I z ∧ a.coeff.A₃=z*a.coeff.A₂ := by
  have he := Bayes.group_mem a.p a.q
  have hl : val p.I.lo*a.moment 2 ≤ a.moment 3 := by
    rw [moment,moment,←integral_const_mul]
    refine integral_mono_ae ((h.mom_int 2).const_mul _) (h.mom_int 3) ?_
    filter_upwards [he] with x hx
    exact (mul_le_mul_of_nonneg_right (hs.state hx).1 (sq_nonneg (a.t x))).trans_eq (by ring)
  have hu : a.moment 3 ≤ val p.I.hi*a.moment 2 := by
    rw [moment,moment,←integral_const_mul]
    refine integral_mono_ae (h.mom_int 3) ((h.mom_int 2).const_mul _) ?_
    filter_upwards [he] with x hx
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hs.state hx).2 (sq_nonneg (a.t x)))
  have hi : 0 ≤ a.moment 2 := integral_nonneg fun _ => sq_nonneg _
  rcases hi.eq_or_lt with hv|hv
  · exact ⟨0,hs.inner₀,show a.moment 3=0*a.moment 2 from by rw [←hv] at hl hu ⊢;linarith⟩
  exact ⟨a.moment 3/a.moment 2,⟨(le_div_iff₀ hv).mpr hl,(div_le_iff₀ hv).mpr hu⟩,
    (div_mul_cancel₀ _ hv.ne').symm⟩

private theorem interval_upper {x y : ℝ} {i : R} (h : Hit i y)
    (hl : Hit i 0) (hx : 0 ≤ x) (hu : x ≤ y) : Hit i x := ⟨hl.1.trans hx,hu.trans h.2⟩

theorem Regular.m₄ (h : a.Regular) (hs : Shape a p) : Hit p.T₄ a.coeff.A₄ := by
  have hx : Hit p.I.square (val p.I.square.hi) :=
    ⟨hs.inner₀.sq.1.trans hs.inner₀.sq.2,le_rfl⟩
  have ht := h.m₂.mul hx
  have hz : Hit N₂ 0 := by odds_constant
  refine interval_upper ht (by simpa only [zero_mul] using! hz.mul hx)
    (integral_nonneg fun _ => by positivity) ?_
  change a.moment 4 ≤ a.moment 2*val p.I.square.hi
  rw [moment,moment,←integral_mul_const]
  refine integral_mono_ae (h.mom_int 4) ((h.mom_int 2).mul_const _) ?_
  filter_upwards [Bayes.group_mem a.p a.q] with x hx
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (hs.state hx).sq.2 (sq_nonneg (a.t x)))

theorem Regular.base (h : a.Regular) : Hit U a.coeff.u₀ := by
  norm_num [Hit,Intv.U,R.bin,val,Intv.D,coeff]
  constructor <;> linarith only [h.u_bound.1,h.u_bound.2]

theorem Regular.q₂ (h : a.Regular) (hs : Shape a p) : Hit p.Q₂ a.coeff.Q₂ := by
  let _ := h.prob
  have hl : 0 ≤ a.coeff.Q₂ := by
    have hi : 0 ≤ ∫ x, a.t x^4-2*a.u₀*a.t x^2+a.u₀^2 ∂a.law :=
      integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith only [sq_nonneg (a.t x^2-a.u₀)]
    have hh : Integrable (fun x => a.t x^4-2*a.u₀*a.t x^2) a.law := (h.mom_int 4).sub ((h.mom_int 2).const_mul _)
    rw [integral_add hh (integrable_const _),
      integral_sub (h.mom_int 4) ((h.mom_int 2).const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul] at hi
    exact hi
  have hm := h.m₄ hs
  have hm₀ : Hit p.T₄ 0 := by
    have hz : Hit N₂ 0 := by odds_constant
    simpa only [zero_mul] using! hz.mul hs.inner₀.sq
  refine interval_upper (hm.add h.base.sq) (by simpa only [add_zero] using! hm₀.add h.base.zeroSq) hl ?_
  have h₂ : 0 ≤ a.coeff.A₂ := integral_nonneg fun _ => sq_nonneg _
  unfold Terms.Q₂
  exact add_le_add_left (sub_le_self _ (mul_nonneg
    (mul_nonneg (by norm_num) h.u_bound.1) h₂)) _

#print axioms Regular.q₂
end AppendixE.Odds.Arc.Local
