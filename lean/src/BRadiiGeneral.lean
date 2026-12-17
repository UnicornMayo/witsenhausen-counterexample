import BLocation
import BWeightShift

noncomputable section
namespace WitsExt.Gap
open Set MeasureTheory
open AppendixA (risk)
set_option maxHeartbeats 1500000
variable {a c C d₀ L x s z : ℝ} {Z : Finset ℝ} {g : ℝ → ℝ} {R : ℝ → ℝ}
variable {ι : ℝ → Type*} {F : ∀ z, Family (ι z)}

def Minimizes (a : ℝ) (e : ℝ → ℝ) (x s : ℝ) :=
  ∀ t, a*(s-x)^2 + e s ≤ a*(t-x)^2 + e t

lemma Minimizes.value {e : ℝ → ℝ} (hm : Minimizes a e x s) :
    H a e x = a*(s-x)^2+e s :=
  IsLeast.csInf_eq ⟨mem_range_self s,by rintro _ ⟨v,rfl⟩; exact hm v⟩

structure Radius (F : ∀ z, Family (ι z)) (g : ℝ → ℝ) (Z : Finset ℝ)
    (R : ℝ → ℝ) (c C d₀ L : ℝ) : Prop where
  valid : ∀ z ∈ Z, (F z).Valid g z
  nonneg : ∀ z ∈ Z, 0 ≤ R z
  slope : 0 < L
  line : ∀ z ∈ Z, ∃ b, c ≤ b ∧ R z ≤ (b-c)/L ∧
    ∀ d, d₀ < d → min C (b-L*d) ≤ (F z).P d

structure Between (g : ℝ → ℝ) (Z : Finset ℝ) (R : ℝ → ℝ) (c d₀ L x s : ℝ)
    : Prop extends Located (risk g) Z c d₀ x s where
  radius : ∀ z, Incident Z x z → c+L*(R z-|s-z|) ≤ projected g s z
  both : ∀ l r, Incident Z x l → Incident Z x r → l ≤ x → x < r →
    (c+L*(R l+l-s))+(c+L*(R r+s-r)) ≤ risk g s

theorem Radius.between (h : Radius F g Z R c C d₀ L)
    (hg : Measurable g) (hs : Integrable (loss one s g)) (hc : risk g s < C)
    (hl : Located (risk g) Z c d₀ x s) :
    Between g Z R c d₀ L x s := by
  have hb (z : ℝ) (hz : Incident Z x z) : c+L*(R z-|s-z|) ≤ projected g s z := by
    obtain ⟨b,_,hR,hm⟩ := h.line z hz.1
    exact (F z).radius h.slope hR (hl.far z hz) hm hg (h.valid z hz.1) hs
      ((full _ _).trans_lt hc)
  refine ⟨hl,hb,?_⟩
  intro l r hi hj hx hy
  have hL := (hl.same l hi.1).mp hx
  have hR : s < r := lt_of_not_ge fun hr => hy.not_ge ((hl.same r hj.1).mpr hr)
  have he := (add_le_add (hb l hi) (hb r hj)).trans (adjacent hL hR.le hg hs)
  rw [abs_of_nonneg (sub_nonneg.mpr hL),abs_of_nonpos (sub_nonpos.mpr hR.le),full] at he
  linarith only [he]

/-- The general B criterion. The state and estimator enter only at the
tested minimizer. Site prices are arbitrary inputs satisfying the local
lemma, with the stated omission test on I. -/
theorem gap_criterion {all I : Set ℝ} {localCost : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hd : 0 < d₀) (hgap : C-c ≤ a*d₀^2)
    (hg : Measurable g) (hs : Integrable (loss one s g))
    (hz : Sites (risk g) a c C d₀ all Z) (hr : Radius F g Z R c C d₀ L)
    (hloc : ∀ z ∈ all, |s-z| ≤ d₀ → min C (localCost z x) ≤ H a (risk g) x)
    (hom : ∀ z ∈ all, z ∉ Z → ∀ v ∈ I, C ≤ localCost z v)
    (hx : x ∈ I) (hmin : Minimizes a (risk g) x s)
    (hC : H a (risk g) x < C)
    (hi : ∀ z, Incident Z x z → H a (risk g) x < localCost z x) :
    Between g Z R c d₀ L x s := by
  have he := hmin.value
  have hc : risk g s < C := by linarith only [hC,he,mul_nonneg ha.le (sq_nonneg (s-x))]
  exact hr.between hg hs hc
    (location ha (AppendixA.risk_nonneg g) hd hgap hz hloc hom hx he hC hi)

/-- A fitted estimator satisfying the existing growth theorem supplies
the integrability requirements automatically. -/
theorem valid_of_estimator (hg : AppendixA.Estimator g) {J : Type*} (A : Family J)
    (hb : ∀ i, E (A.weight i) z g ≤ A.ξ i) : A.Valid g z :=
  fun i => ⟨loss_int _ hg z,hb i⟩
end WitsExt.Gap
