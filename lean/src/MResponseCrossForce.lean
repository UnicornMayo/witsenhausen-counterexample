import MResponseCrossLimits

/-! At states separated from the candidate first-order motion by a
nonzero multiple of |ε|, all minimizing actions are on the prescribed
side of the old midpoint. A subsequence argument allows arbitrary choices
of minimizing actions under perturbation. -/
noncomputable section
namespace MainPaper.Response
open Set Filter Topology
set_option maxHeartbeats 1800000

variable {a x₀ l r v c s w ε : ℝ} {e : ℝ → ℝ → ℝ} {D : ℝ → ℝ}

private theorem compare_action (hε : ε ≠ 0) (hw : Minimum a (e 0) x₀ w)
    (hs : Minimum a (e ε) (x₀ + ε*v + |ε| * c) s) :
    0 ≤ |(e ε s - e 0 s)/ε - (e ε w - e 0 w)/ε - 2*a*(s-w)*v| +
      2*a*(s-w)*c := by
  let E := (e ε s - e 0 s)/ε - (e ε w - e 0 w)/ε - 2*a*(s-w)*v
  have h : ε*E ≤ |ε| * (2*a*(s-w)*c) := by
    unfold E
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hε,mul_div_cancel₀ _ hε]
    linarith only [hw s, hs w]
  have hh : -(|ε| * |E|) ≤ ε*E := by rw [← abs_mul]; exact neg_abs_le _
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hε)
  change |ε| * 0 ≤ |ε| * (|E| + 2*a*(s-w)*c)
  rw [mul_zero,mul_add]
  exact neg_le_iff_add_nonneg'.mp (hh.trans h)

private theorem bias (hε : ℝ → ℝ → ℝ) (d : ℝ → ℝ) {E V : ℕ → ℝ}
    (hd : Variation hε d) (he : Tendsto E atTop (𝓝[≠] 0)) (hs : Tendsto V atTop (𝓝 s))
    (hw : Minimum a (hε 0) x₀ w)
    (hmin : ∀ n, Minimum a (hε (E n)) (x₀ + E n*v + |E n| * c) (V n))
    (hv : d s - d w = 2*a*(s-w)*v) : 0 ≤ 2*a*(s-w)*c := by
  have h₀ : Tendsto (fun n => (hε (E n) (V n) - hε 0 (V n))/E n)
      atTop (𝓝 (d s)) := (hd s).comp (he.prodMk hs)
  have h₁ : Tendsto (fun n => (hε (E n) w - hε 0 w)/E n)
      atTop (𝓝 (d w)) := (hd w).comp (he.prodMk tendsto_const_nhds)
  have h₂ := (hs.sub_const w).const_mul (2*a)
  have ht := ((h₀.sub h₁).sub (h₂.mul_const v)).abs.add (h₂.mul_const c)
  rw [hv,sub_self,abs_zero,zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards [(tendsto_nhdsWithin_iff.mp he).2] with n hn
  exact compare_action hn hw (hmin n)

theorem force (ha : 0 < a) (hlr : l < r) (hn : ∀ ε s, 0 ≤ e ε s)
    (hc : Continuous (e 0)) (hd : Variation e D)
    (hm : ∀ s, Minimum a (e 0) x₀ s ↔ s = l ∨ s = r)
    (hv : 2*a*(r-l)*v = D r - D l) (hcz : c ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ s, Minimum a (e ε) (x₀ + ε*v + |ε| * c) s →
      0 < c*(s-(l+r)/2) := by
  by_contra hh
  have hbad : ∃ᶠ ε in 𝓝[≠] (0 : ℝ), ∃ s, Minimum a (e ε) (x₀ + ε*v + |ε| * c) s ∧
      c*(s-(l+r)/2) ≤ 0 := by
    simpa only [not_forall,not_imp,not_lt,exists_prop] using (not_eventually.mp hh)
  obtain ⟨E,hE,hbad⟩ := exists_seq_forall_of_frequently hbad
  choose V hmin hle using hbad
  have hx : Tendsto (fun n => x₀ + E n*v + |E n| * c) atTop (𝓝 x₀) := by
    have h := (tendsto_nhdsWithin_iff.mp hE).1
    simpa only [abs_zero,zero_mul,add_zero] using
      ((h.mul_const v).const_add x₀).add (h.abs.mul_const c)
  obtain ⟨s,φ,hφ,hV⟩ := compact_min ha hn hc hd hE hx hmin
  have hE' := hE.comp hφ.tendsto_atTop
  have hs := (hm s).mp (moving_min hc hd hE' (hx.comp hφ.tendsto_atTop) hV
    (fun n => hmin (φ n)))
  obtain ⟨w,hw,heq,hdw⟩ : ∃ w, Minimum a (e 0) x₀ w ∧
      s-w = 2*(s-(l+r)/2) ∧ D s - D w = 2*a*(s-w)*v := by
    rcases hs with hs|hs
    · rw [hs]
      exact ⟨r,(hm r).mpr (Or.inr rfl),by ring,by linarith only [hv]⟩
    rw [hs]
    exact ⟨l,(hm l).mpr (Or.inl rfl),by ring,hv.symm⟩
  have hbl := bias e D hd hE' hV hw (c := c) (fun n => hmin (φ n)) hdw
  have hnon : c*(s-(l+r)/2) ≤ 0 :=
    le_of_tendsto ((hV.sub_const ((l+r)/2)).const_mul c) (Eventually.of_forall fun n => hle (φ n))
  have hne : s-(l+r)/2 ≠ 0 := by rcases hs with h|h <;> linarith
  have hlt := hnon.lt_of_ne (mul_ne_zero hcz hne)
  rw [heq] at hbl
  linarith only [hbl, mul_neg_of_pos_of_neg ha hlt]

#print axioms force
end MainPaper.Response
