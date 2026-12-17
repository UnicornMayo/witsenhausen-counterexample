import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The source estimate of Appendix C. The active comparison may be chosen
separately at each source point. Its location error has bounded range.
The mark error may be arbitrarily correlated with that error.
-/
open MeasureTheory
namespace AppendixC.Source
variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- A finite probability vector. -/
structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def Law.avg (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ i, p.w i * f i

/-- A centered displacement supported on one mesh cell. -/
def Cell (p : Law Ω) (h : ℝ) (e : Ω → ℝ) : Prop :=
  p.avg e = 0 ∧ ∃ l r : ℝ, l ≤ r ∧ r - l ≤ h ∧
    ∀ i, 0 < p.w i → l ≤ e i ∧ e i ≤ r

/-- One active branch suffices to bound the whole minimum.
The linear term may include the mark displacement. -/
def Support (p : Law Ω) (h y : ℝ) (f : Ω → ℝ) : Prop :=
  ∃ e b : Ω → ℝ, Cell p h e ∧ p.avg b = 0 ∧
    ∀ i, 0 < p.w i → f i ≤ y + b i + (1/25) * e i ^ 2

lemma avg_linear (p : Law Ω) {e m : Ω → ℝ} (he : p.avg e = 0)
    (hm : p.avg m = 0) (a b : ℝ) : p.avg (fun i => a * e i + b * m i) = 0 := by
  unfold Law.avg at *
  calc
    _ = a * (∑ i, p.w i * e i) + b * (∑ i, p.w i * m i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [he, hm]; ring

lemma Support.bound {p : Law Ω} {h y : ℝ} {f : Ω → ℝ} (H : Support p h y f) :
    p.avg f ≤ y + h ^ 2 / 100 := by
  obtain ⟨e,b,⟨he,l,r,hl,hw,hr⟩,hb,hf⟩ := H
  have hh : (r-l)^2 ≤ h^2 := by nlinarith
  unfold Law.avg at *
  calc
    _ ≤ ∑ i, (p.w i * (y + h ^ 2 / 100) + p.w i * b i +
          ((l+r)/25) * (p.w i * e i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (p.nonneg i).eq_or_lt with h0|hp
      · simp [← h0]
      have hr' := hr i hp
      have hq : f i ≤ y + h ^ 2 / 100 + b i + (l+r)/25 * e i := by
        nlinarith only [hf i hp, hh, sq_nonneg (l+r),
          mul_nonneg (sub_nonneg.mpr hr'.1) (sub_nonneg.mpr hr'.2)]
      linarith only [mul_le_mul_of_nonneg_left hq hp.le]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, p.total, he, hb]
      ring

lemma Support.constant {p : Law Ω} {h y : ℝ} {f : Ω → ℝ} (hh : 0 ≤ h)
    (hf : ∀ i, 0 < p.w i → f i ≤ y) : Support p h y f := by
  refine ⟨fun _ => 0, fun _ => 0, ⟨?_, 0, 0, le_rfl, by simpa, by simp⟩, ?_, ?_⟩
  · simp [Law.avg]
  · simp [Law.avg]
  · simpa

/-- The unconstrained local branch, at a fixed displacement t.
Here u is x-z and v is x-z+τ. The variation in v is affine in the cell.
This includes the cap .31 by taking t = 0 and c = .31.
Use the location error with reversed sign when varying z. -/
lemma Support.site {p : Law Ω} {h y : ℝ} {f e m : Ω → ℝ}
    {u v t c s k : ℝ} (hc : Cell p h e) (hm : p.avg m = 0)
    (ht : 0 ≤ t) (hy : u^2/25 + c - (2/25)*t*|v| ≤ y)
    (hf : ∀ i, 0 < p.w i → f i ≤
      (u + e i)^2/25 + c + k * m i - (2/25)*t*|v + s * e i|) :
    Support p h y f := by
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv] at hy
    refine ⟨e, _, hc, avg_linear p hc.1 hm ((2/25)*(u-t*s)) k, fun i hi => ?_⟩
    nlinarith only [hy, hf i hi, mul_le_mul_of_nonneg_left (le_abs_self (v+s*e i)) ht]
  · rw [abs_of_neg (lt_of_not_ge hv)] at hy
    refine ⟨e, _, hc, avg_linear p hc.1 hm ((2/25)*(u+t*s)) k, fun i hi => ?_⟩
    nlinarith only [hy, hf i hi, mul_le_mul_of_nonneg_left (neg_le_abs (v+s*e i)) ht]

lemma positive_square (u e : ℝ) :
    (max (u+e) 0)^2 ≤ (max u 0)^2 + 2 * max u 0 * e + e^2 := by
  rcases le_total u 0 with h|h
  · rw [max_eq_right h]
    rcases le_total (u+e) 0 with hh|hh
    · rw [max_eq_right hh]; nlinarith
    · rw [max_eq_left hh]; nlinarith
  · rw [max_eq_left h]
    rcases le_total (u+e) 0 with hh|hh
    · rw [max_eq_right hh]; nlinarith [sq_nonneg (u+e)]
    · rw [max_eq_left hh]; nlinarith

lemma Support.wing {p : Law Ω} {h y : ℝ} {f e : Ω → ℝ}
    {u c : ℝ} (hc : Cell p h e) (hy : c + (max u 0)^2/25 ≤ y)
    (hf : ∀ i, 0 < p.w i → f i ≤ c + (max (u+e i) 0)^2/25) :
    Support p h y f := by
  refine ⟨e, _, hc, avg_linear p hc.1 hc.1 ((2/25)*max u 0) 0, fun i hi => ?_⟩
  nlinarith only [positive_square u (e i), hy, hf i hi]

/-- If the two ends of the forbidden interval are separated by more
than twice the maximal perturbation, one end is inactive on every draw. -/
lemma Support.interval {p : Law Ω} {h y : ℝ} {f e d : Ω → ℝ}
    {u v c : ℝ} (he : Cell p h e) (hd : Cell p h d)
    (hs : u + v + 2*h ≤ 0)
    (heu : ∀ i, 0 < p.w i → e i ≤ h) (hdu : ∀ i, 0 < p.w i → d i ≤ h)
    (hy : c + (max u 0)^2/25 + (max v 0)^2/25 ≤ y)
    (hf : ∀ i, 0 < p.w i → f i ≤
      c + (max (u+e i) 0)^2/25 + (max (v+d i) 0)^2/25) :
    Support p h y f := by
  by_cases hv : v+h ≤ 0
  · apply Support.wing (u := u) (c := c) he (by nlinarith [sq_nonneg (max v 0)])
    intro i hi
    have hq := hf i hi
    rw [max_eq_right (show v+d i ≤ 0 by linarith [hdu i hi])] at hq
    simpa using hq
  · apply Support.wing (u := v) (c := c) hd (by nlinarith [sq_nonneg (max u 0)])
    intro i hi
    have hq := hf i hi
    rw [max_eq_right (show u+e i ≤ 0 by linarith [heu i hi])] at hq
    simpa using hq

/-- Squared distance to an interval of any nonnegative length. Here
u = left - x, v = x - right. The projection at x gives a trial point
for every x + e. -/
lemma interval_square (u v e : ℝ) (huv : u+v ≤ 0) :
    (max (u-e) 0)^2 + (max (v+e) 0)^2 ≤
      (max u 0)^2 + (max v 0)^2 + 2 * (max v 0 - max u 0) * e + e^2 := by
  have ha : max (u-e) 0 ≤ |max u 0 - max v 0 - e| := by
    apply max_le _ (abs_nonneg _)
    apply le_trans _ (le_abs_self _)
    rcases le_total v 0 with h|h
    · rw [max_eq_right h]; linarith [le_max_left u 0]
    · rw [max_eq_left h]; linarith [le_max_right u 0]
  have hb : max (v+e) 0 ≤ |max u 0 - max v 0 - e| := by
    apply max_le _ (abs_nonneg _)
    apply le_trans _ (neg_le_abs _)
    rcases le_total u 0 with h|h
    · rw [max_eq_right h]; linarith [le_max_left v 0]
    · rw [max_eq_left h]; linarith [le_max_right v 0]
  have h1 := pow_le_pow_left₀ (le_max_right (u-e) 0) ha 2
  have h2 := pow_le_pow_left₀ (le_max_right (v+e) 0) hb 2
  rw [sq_abs] at h1 h2
  have hp := mul_nonneg (le_max_right u 0) (le_max_right v 0)
  by_cases hu : u-e ≤ 0
  · rw [max_eq_right hu]; nlinarith only [hp,h2]
  · rw [max_eq_right (show v+e ≤ 0 by linarith)]; nlinarith only [hp,h1]

lemma Support.mesh_interval {p : Law Ω} {h y : ℝ} {f e : Ω → ℝ}
    {u v c : ℝ} (he : Cell p h e) (hs : u+v ≤ 0)
    (hy : c + (max u 0)^2/25 + (max v 0)^2/25 ≤ y)
    (hf : ∀ i, 0 < p.w i → f i ≤
      c + (max (u-e i) 0)^2/25 + (max (v+e i) 0)^2/25) :
    Support p h y f := by
  refine ⟨e, _, he, avg_linear p he.1 he.1 ((2/25)*(max v 0 - max u 0)) 0,
    fun i hi => ?_⟩
  nlinarith only [interval_square u v (e i) hs, hy, hf i hi]

lemma swap (p : Law Ω) (w : I → ℝ) (node : Ω → I → ℝ) :
    p.avg (fun o => ∑ i, w i * node o i) =
      ∑ i, w i * p.avg (fun o => node o i) := by
  simp only [Law.avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma law_le (p : Law Ω) {f g : Ω → ℝ} {d : ℝ} (hf : ∀ o, f o ≤ g o + d) :
    p.avg f ≤ p.avg g + d := by
  calc
    _ ≤ ∑ o, p.w o * (g o + d) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (p.nonneg i)
    _ = _ := by
      simp only [Law.avg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul]

lemma law_floor (p : Law Ω) {f : Ω → ℝ} {c : ℝ} (hf : ∀ o, c ≤ f o) :
    c ≤ p.avg f := by
  calc
    _ = ∑ o, p.w o * c := by rw [← Finset.sum_mul, p.total, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (p.nonneg i)

/-- Combine location and mark rounding with source interpolation. -/
lemma interpolate (p : Law Ω) {w : I → ℝ} {y : ℝ} {draw : Ω → ℝ} {node : Ω → I → ℝ}
    (hdraw : Support p (1/20) y draw)
    (hmesh : ∃ q : Law I, q.w = w ∧ ∀ o, Support q (1/80) (draw o) (node o)) :
    (∑ i, w i * p.avg (fun o => node o i)) ≤ y + (1/40000 + 1/640000) := by
  obtain ⟨q,rfl,hq⟩ := hmesh
  rw [← swap]
  have h := law_le p (f := fun o => q.avg (node o)) (g := draw)
    (d := (1/80)^2/100) fun o => (hq o).bound
  change p.avg (fun o => q.avg (node o)) ≤ _
  linarith only [h, hdraw.bound]

/-- Floors of source masses may increase a signed price. A single global
deduction suffices, even when the retained source has mass below one. -/
lemma hat_loss {mass exact price : I → ℝ} {T : ℝ}
    (h : ∀ i, mass i ≤ exact i) (ht : ∑ i, mass i = T)
    (h1 : ∑ i, exact i ≤ 1) (hl : ∀ i, -(1/100) ≤ price i) :
    (∑ i, mass i * price i) ≤ (∑ i, exact i * price i) + (1-T)/100 := by
  calc
    _ ≤ ∑ i, (exact i * price i + (exact i - mass i) * (1/100)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith only [mul_nonneg (sub_nonneg.mpr (h i))
        (sub_nonneg.mpr (hl i))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ht]
      linarith

/-- The source interface. The measure is the restricted source, not
renormalized. No measurability assumption on the active branch selection
is needed. The node prices may already be rounded down. -/
theorem transfer {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (p : Law Ω) (hat : I → X → ℝ) (y : X → ℝ) (node : Ω → I → ℝ)
    (mass : I → ℝ)
    (hμ : μ.real Set.univ ≤ 1) (hhat : ∀ i, Integrable (hat i) μ)
    (hy : Integrable y μ)
    (hpoint : ∀ᵐ x ∂μ, ∃ (draw : Ω → ℝ) (q : Law I),
      Support p (1/20) (y x) draw ∧ q.w = (fun i => hat i x) ∧
      ∀ o, Support q (1/80) (draw o) (node o))
    (hmass : ∀ i, mass i ≤ ∫ x, hat i x ∂μ)
    (hT : ∑ i, mass i = 1999871702 / 2000000000)
    (hfloor : ∀ o i, -(1/100) ≤ node o i) :
    p.avg (fun o => ∑ i, mass i * node o i) - 0.00002720399 ≤ ∫ x, y x ∂μ := by
  let price := fun i => p.avg (fun o => node o i)
  have hh : (∑ i, ∫ x, hat i x ∂μ) ≤ 1 := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hhat i)]
    have he : (fun x => ∑ i, hat i x) =ᵐ[μ] (fun _ => (1:ℝ)) := by
      filter_upwards [hpoint] with x hx
      obtain ⟨_,q,_,hw,_⟩ := hx
      exact hw ▸ q.total
    rw [integral_congr_ae he, integral_const, smul_eq_mul, mul_one]
    exact hμ
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => hat i x * price i) μ :=
    fun i _ => (hhat i).mul_const _
  have hbound : (∑ i, (∫ x, hat i x ∂μ) * price i) ≤
      (∫ x, y x ∂μ) + (1 / 40000 + 1 / 640000) := by
    have he : (fun x => ∑ i, hat i x * price i) ≤ᵐ[μ]
        fun x => y x + (1 / 40000 + 1 / 640000) := by
      filter_upwards [hpoint] with x hx
      obtain ⟨v,q,hd,hw,hq⟩ := hx
      exact interpolate p hd ⟨q,hw,hq⟩
    have hmono := integral_mono_ae (integrable_finsetSum Finset.univ hi)
      (hy.add (integrable_const _)) he
    simp only [Pi.add_apply] at hmono
    rw [integral_finsetSum Finset.univ hi, integral_add hy (integrable_const _),
      integral_const, smul_eq_mul] at hmono
    simp only [integral_mul_const] at hmono
    linarith only [hmono,hμ]
  have hf : ∀ i, -(1/100) ≤ price i := fun i => law_floor p (fun o => hfloor o i)
  have hround := hat_loss hmass hT hh hf
  rw [swap]
  change (∑ i, mass i * price i) - _ ≤ _
  linarith only [hround,hbound]

end AppendixC.Source
