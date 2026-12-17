import DSwitch

/-! The first distant minimizing action can occur at an isolated tie.
No prescription for the value of the policy at a switch is used. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set
set_option maxHeartbeats 1100000
variable {g : ℝ → ℝ} {y n m q s t x v u : ℝ}

theorem short_up (hg : Estimator g) (hy : Accurate g y) (hx : y ≤ x) (hb : x-y ≤ 4.4)
    (hs : Minimum g x s) : Short g y x s ∨ 3.0225 < s-y := by
  have ha := hy.lb hg hs hx
  rcases dichotomy hg hy.stat hy.low hs ha (.inl hb) with ⟨h₁,h₂,h₃,h₄⟩|h
  · left
    refine ⟨hs,?_,h₂,?_,?_⟩ <;>
      simp only [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr hx)] <;> assumption
  exact .inr h

structure Departure (g : ℝ → ℝ) (y q s t : ℝ) : Prop where
  est : Estimator g
  center : Accurate g y
  lower : 2.20 < q-y
  upper : q-y ≤ 4.40
  old : Short g y q s
  new : Minimum g q t
  far : 3.0225 < t-y
  least : ∀ v, Minimum g q v → v = s ∨ t ≤ v

theorem outward (hg : Estimator g) (hy : Accurate g y)
    (hno : ¬ ∃ s, Short g y (y+4.40) s) : ∃ q s t, Departure g y q s t := by
  have hh (x : ℝ) (hx : x ∈ Icc y (y+4.40)) (v : ℝ) (hv : Minimum g x v) :
      v ∈ Icc y (y+0.59) ∨ v ∈ Icc (y+3.0225) (y+10) := by
    have ha := hy.lb hg hv hx.1
    have hb : x-y ≤ 4.4 := by linarith [hx.2]
    rcases short_up hg hy hx.1 hb hv with hl|hr
    · exact .inl ⟨ha,by linarith [(abs_lt.mp hl.near).2]⟩
    refine .inr ⟨by linarith,?_⟩
    have ht := hv y
    unfold cost at ht
    have hw := pow_le_pow_left₀ (sub_nonneg.mpr hx.1) hb 2
    by_contra! h
    have hd := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5.5) (show 5.5 ≤ v-x by linarith) 2
    linarith only [hd,hw,hy.low,ht,risk_nonneg g v]
  have he : ∃ v ∈ Icc (y+3.0225) (y+10), Minimum g (y+4.40) v := by
    obtain ⟨v,hv⟩ := minimum_exists hg (y+4.40)
    refine ⟨v,(hh _ ⟨by linarith,le_rfl⟩ _ hv).resolve_left ?_,hv⟩
    intro hl
    exact hno ⟨v,(short_up hg hy (by linarith) (by linarith) hv).resolve_right
      (fun h => by linarith [hl.2])⟩
  obtain ⟨q,hq,⟨s,⟨_,hs⟩,hm⟩,v,hv,hn⟩ := overlap hg (by linarith)
    ⟨y,⟨le_rfl,by linarith⟩,hy.minimum hg⟩ he hh
  have hb : q-y ≤ 4.4 := by linarith [hq.2]
  have hold := (short_up hg hy hq.1 hb hm).resolve_right fun h => by linarith
  have hc : IsClosed {t | Minimum g q t} := by
    have hr : Continuous (risk g) := continuous_iff_continuousAt.mpr
      fun z => (hg.risk_diff z).continuousAt
    have heq : {t | Minimum g q t} = ⋂ z : ℝ, {t | cost g q t ≤ cost g q z} := by
      ext t; simp only [mem_ofPred_eq, Minimum, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun z => isClosed_le (by unfold cost; fun_prop) continuous_const
  obtain ⟨t,⟨ht,htm⟩,hle⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
    (show (Icc (y+3.0225) (y+10) ∩ {t | Minimum g q t}).Nonempty from ⟨v,hv,hn⟩)
  have hm' : Minimum g q t := htm
  have hf := (short_up hg hy hq.1 hb hm').resolve_left
    fun h => by linarith [ht.1,(abs_lt.mp h.near).2]
  refine ⟨q,s,t,hg,hy,?_,by linarith,hold,hm',hf,?_⟩
  · by_contra! h
    linarith [distant_excluded hg hy.low hm' (by linarith)]
  intro u hu
  rcases hh q hq u hu with hl|hr
  · exact .inl (((short_up hg hy hq.1 hb hu).resolve_right
      fun h => by linarith [hl.2]).unique hold hg)
  exact .inr (hle ⟨hr,hu⟩)

namespace Departure
variable (h : Departure g y q s t)
include h

theorem before (hx : x ∈ Ico y q) (hv : Minimum g x v) : Short g y x v := by
  have ho := action_order h.est hv h.old.best hx.2
  exact (short_up h.est h.center hx.1 (by linarith [hx.2,h.upper]) hv).resolve_right
    fun h' => by linarith [(abs_lt.mp h.old.near).2]

theorem after (hx : q < x) (hv : Minimum g x v) : t < v :=
  action_order h.est h.new hv hx

theorem continues (hn : Accurate g n) (hl : y < n) (hu : n-y ≤ 8.06) :
    Tie g y n q s t := by
  have hp : Adjacent g y n := ⟨h.est,h.center,hn,hl,hu⟩
  have hq : q < n := by
    by_contra! hb
    linarith [hn.lb h.est h.old.best hb,(abs_lt.mp h.old.near).2,hp.gap]
  refine ⟨hp,⟨by linarith [h.lower],hq⟩,h.old,?_⟩
  exact (hp.cover ⟨by linarith [h.lower],hq.le⟩ h.new).resolve_left
    fun ht => by linarith [(abs_lt.mp ht.near).2,h.far]
end Departure

theorem successor_unique (hg : Estimator g) (hy : Accurate g y)
    (hm : Accurate g m) (hn : Accurate g n) (hl : y < m) (hr : y < n)
    (hu : m-y ≤ 8.06) (hv : n-y ≤ 8.06) : m = n := by
  have h (m n : ℝ) (ha : Accurate g m) (hb : Accurate g n) (hc : y < m)
      (hd : m < n) (he : n-y ≤ 8.06) : False := by
    have hp : Adjacent g y n := ⟨hg,hy,hb,hc.trans hd,he⟩
    rcases hp.cover ⟨hc.le,hd.le⟩ (ha.minimum hg) with hm'|hn'
    · linarith [hy.gap ha hg hc,(abs_lt.mp hm'.near).2]
    linarith [ha.gap hb hg hd,(abs_lt.mp hn'.near).1]
  rcases lt_trichotomy m n with h'|h'|h'
  · exact (h m n hm hn hl h' hv).elim
  · exact h'
  exact (h n m hn hm hr h' hu).elim
#print axioms outward
#print axioms Departure.continues
#print axioms successor_unique
end AppendixD
