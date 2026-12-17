import BRadiiGeneral
import ADeriv

noncomputable section
namespace WitsExt.Gap
open Set MeasureTheory
open AppendixA (risk)
set_option maxHeartbeats 1800000
variable {g : ℝ → ℝ} {Z : Finset ℝ} {a c C L x s d₀ z : ℝ} {R : ℝ → ℝ}

theorem minimum_exists (ha : 0 < a) {e : ℝ → ℝ} (he : Continuous e)
    (hn : ∀ s, 0 ≤ e s) (x : ℝ) : ∃ s, Minimizes a e x s := by
  let f := fun u => a*(u-x)^2+e u
  have hc : Continuous f := by unfold f; fun_prop
  let r := Real.sqrt (e x/a)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hx : x ∈ Icc (x-r) (x+r) := ⟨by linarith,by linarith⟩
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ hc.continuousOn
  refine ⟨s,fun v => ?_⟩
  by_cases h : v ∈ Icc (x-r) (x+r)
  · exact hs h
  refine (hs hx).trans ?_
  have hv : r < |v-x| := by
    by_contra! hh
    exact h ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
  have hsq := pow_le_pow_left₀ hr hv.le 2
  rw [sq_abs,show r^2 = e x/a from Real.sq_sqrt (div_nonneg (hn _) ha.le),
    div_le_iff₀ ha] at hsq
  unfold f
  linarith only [hsq,hn v]

theorem value_concave (ha : 0 < a) {e : ℝ → ℝ} (he : Continuous e)
    (hn : ∀ s, 0 ≤ e s) : ConcaveOn ℝ univ (fun x => H a e x - a*x^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  obtain ⟨s,h⟩ := minimum_exists ha he hn (u*x+v*y)
  rw [h.value]
  have hle (t : ℝ) : H a e t ≤ a*(s-t)^2+e s :=
    csInf_le (bounded_cost ha hn t) (mem_range_self s)
  have h1 := mul_le_mul_of_nonneg_left (hle x) hu
  have h2 := mul_le_mul_of_nonneg_left (hle y) hv
  linarith only [h1,h2,congrArg (fun z => z*(a*s^2+e s)) huv]

/-- The one-sided quadratic distance bound for general parameters. -/
theorem distance_charge {d q e : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hs : 4*a*(C-c) ≤ L^2) (he : c ≤ e) (hc : a*d^2+e < C)
    (hw : c+L*q ≤ e) : c+a*(max (q+d) 0)^2 ≤ a*d^2+e := by
  rcases le_total (q+d) 0 with h|h
  · rw [max_eq_right h]; linarith only [he,mul_nonneg ha.le (sq_nonneg d)]
  rw [max_eq_left h]
  rcases le_total q 0 with hn|hn
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h
      (show q+d ≤ d by linarith) 2) ha.le,he]
  have ht : 2*a*(q+d) ≤ L := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [hs,sq_nonneg (2*a*d-L),mul_lt_mul_of_pos_left hc ha,
      mul_le_mul_of_nonneg_left hw ha.le]
  have ht' : a*(q+2*d) ≤ L := by linarith only [ht,mul_nonneg ha.le hn]
  linarith only [hw,mul_le_mul_of_nonneg_right ht' hn]

lemma Between.walls (h : Between g Z R c d₀ L x s) (hg : AppendixA.Estimator g)
    (ha : 0 < a) (hL : 0 < L) (hs : 4*a*(C-c) ≤ L^2)
    (hc : a*(s-x)^2 + risk g s < C) (hz : Incident Z x z) :
    (z ≤ x → c+a*(max (z+R z-x) 0)^2 ≤ a*(s-x)^2 + risk g s) ∧
    (x < z → c+a*(max (x-(z-R z)) 0)^2 ≤ a*(s-x)^2 + risk g s) := by
  have hp := (h.radius z hz).trans ((project_le hg.measurable
    (Set.left_mem_uIcc (a:=s) (b:=z)) (loss_int one hg s)).trans_eq (full s g))
  constructor
  · intro hx
    rw [abs_of_nonneg (sub_nonneg.mpr ((h.same z hz.1).mp hx))] at hp
    have hb := distance_charge ha hL hs h.high.le hc hp
    rwa [show R z-(s-z)+(s-x)=z+R z-x by ring] at hb
  · intro hx
    have hz' : s < z := lt_of_not_ge fun hh => hx.not_ge ((h.same z hz.1).mpr hh)
    rw [abs_of_neg (sub_neg.mpr hz')] at hp
    have hc' : a*(x-s)^2+risk g s < C := by linarith only [hc]
    have hb := distance_charge ha hL hs h.high.le hc' hp
    rw [show R z- -(s-z)+(x-s)=x-(z-R z) by ring] at hb
    linarith only [hb]

lemma Between.open_gap (h : Between g Z R c d₀ L x s) {l r : ℝ}
    (hL : 0 < L) (hc : risk g s < C)
    (hl : Incident Z x l) (hr : Incident Z x r) (hx : l ≤ x) (hy : x < r) :
    R l+R r+(2*c-C)/L < r-l := by
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hL]
  linarith only [hc,h.both l r hl hr hx hy]
end WitsExt.Gap
