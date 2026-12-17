import SourceDraw
import SourceHats
import SourceWing

/-! Local geometry for the active comparisons in Appendix C. -/
namespace AppendixC.Source
variable {Ω : Type*} [Fintype Ω]

/-- The clipped tilt is affine throughout any one location cell. -/
noncomputable def tilt (z : ℝ) := max (-1.4) (min 1.4 (z/8))

lemma tilt_affine (i : ℤ) :
    ∃ s : ℝ, ∀ x y : ℝ,
      x ∈ Set.Icc ((i:ℝ)/20) (((i:ℝ)+1)/20) →
      y ∈ Set.Icc ((i:ℝ)/20) (((i:ℝ)+1)/20) →
        tilt y = tilt x + s*(y-x) := by
  by_cases hi : i < -224
  · have hh : (i:ℝ) ≤ -225 := by exact_mod_cast (show i ≤ -225 by omega)
    refine ⟨0, fun x y hx hy => ?_⟩
    have hs : ∀ u : ℝ, u ≤ ((i:ℝ)+1)/20 → tilt u = -1.4 := by
      intro u hu
      unfold tilt
      rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    rw [hs x hx.2,hs y hy.2]; ring
  by_cases hj : 224 ≤ i
  · have hh : (224:ℝ) ≤ i := by exact_mod_cast hj
    refine ⟨0, fun x y hx hy => ?_⟩
    have hs : ∀ u : ℝ, (i:ℝ)/20 ≤ u → tilt u = 1.4 := by
      intro u hu
      unfold tilt
      rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
    rw [hs x hx.1,hs y hy.1]; ring
  · have hl : (-224:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt hi)
    have hr : (i:ℝ) ≤ 223 := by exact_mod_cast (show i ≤ 223 by omega)
    refine ⟨1/8, fun x y hx hy => ?_⟩
    have hs : ∀ u : ℝ, u ∈ Set.Icc ((i:ℝ)/20) (((i:ℝ)+1)/20) → tilt u = u/8 := by
      intro u hu
      unfold tilt
      rw [min_eq_right (by linarith [hu.2]),max_eq_right (by linarith [hu.1])]
    rw [hs x hx,hs y hy]; ring

noncomputable def WA (t m : ℝ) :=
  m+(1.039+5.7*m)*t^2-(0.52+16*m)*t^3
noncomputable def WC (t m : ℝ) :=
  m+0.04*t^2+(1.031/3-m)*(1.5-0.5*t)*t^2

/-- Both actual site types satisfy the same marked support lemma. -/
lemma Support.local {p : Law Ω} {h y : ℝ} {f e m : Ω → ℝ}
    {u v t s z : ℝ} (A : Bool) (hc : Cell p h e) (hm : p.avg m = 0)
    (ht : 0 ≤ t)
    (hy : u^2/25 + (if A then WA t z else WC t z) - (2/25)*t*|v| ≤ y)
    (hf : ∀ i, 0 < p.w i → f i ≤
      (u + e i)^2/25 + (if A then WA t (z + m i) else WC t (z + m i)) -
        (2/25)*t*|v + s * e i|) :
    Support p h y f := by
  cases A
  · apply Support.site (k:=1-(1.5-0.5*t)*t^2) (s:=s) hc hm ht hy
    intro i hi
    apply (hf i hi).trans_eq
    simp only [Bool.false_eq_true,ite_false,WC]
    ring
  · apply Support.site (k:=1+5.7*t^2-16*t^3) (s:=s) hc hm ht hy
    intro i hi
    apply (hf i hi).trans_eq
    simp only [ite_true,WA]
    ring

lemma Cell.bounded {p : Law Ω} {h : ℝ} {e : Ω → ℝ} (he : Cell p h e)
    (i : Ω) (hi : 0 < p.w i) : |e i| ≤ h := by
  obtain ⟨hz,l,r,_,hw,hb⟩ := he
  have hl : l ≤ p.avg e := by
    calc
      _ = ∑ j, p.w j * l := by rw [← Finset.sum_mul,p.total,one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases (p.nonneg j).eq_or_lt with h0|hp
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (hb _ hp).1 hp.le
  have hr : p.avg e ≤ r := by
    calc
      _ ≤ ∑ j, p.w j * r := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases (p.nonneg j).eq_or_lt with h0|hp
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (hb _ hp).2 hp.le
      _ = _ := by rw [← Finset.sum_mul,p.total,one_mul]
  rw [abs_le]
  constructor <;> linarith [(hb i hi).1,(hb i hi).2]

/-- Moving either end of a candidate distance interval outward can
only decrease its price. -/
lemma interval_enlarge {l r l' r' x : ℝ} (hl : l' ≤ l) (hr : r ≤ r') :
    (max (l'-x) 0)^2 + (max (x-r') 0)^2 ≤ (max (l-x) 0)^2 + (max (x-r) 0)^2 := by
  exact add_le_add
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_left_or_right hl) 2)
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hr x) le_rfl) 2)
where
  max_le_max_left_or_right (h : l' ≤ l) : max (l'-x) 0 ≤ max (l-x) 0 :=
    max_le_max (sub_le_sub_right h x) le_rfl

lemma high_true {k : ℕ} {r s : ℤ} {d R T : ℝ}
    (hr : (r:ℝ)/360 ≤ R) (hs : (s:ℝ)/360 ≤ T)
    (hd : d ≤ (k:ℝ)/20 + 1/20) (hk : 18*((k:ℤ)+1) ≤ r+s+200) :
    d ≤ R+T+5/9 := by
  have hh : 18*((k:ℝ)+1) ≤ (r:ℝ)+s+200 := by exact_mod_cast hk
  linarith

lemma low_separation {k : ℕ} {r s : ℤ}
    (hr : r ≤ 1800) (hs : s ≤ 1800)
    (hk : r+s+200 < 18*((k:ℤ)+1) ∨ 200 ≤ k) :
    (r:ℝ)/360 + (s:ℝ)/360 ≤ (k:ℝ)/20 ∧
    (k < 200 → (r:ℝ)/360 + (s:ℝ)/360 + 0.50 < (k:ℝ)/20) := by
  rcases hk with h|h
  · have hh : (r:ℝ)+s+200 < 18*((k:ℝ)+1) := by exact_mod_cast h
    constructor
    · linarith
    · intro; linarith
  · have h1 : (r:ℝ) ≤ 1800 := by exact_mod_cast hr
    have h2 : (s:ℝ) ≤ 1800 := by exact_mod_cast hs
    have h3 : (200:ℝ) ≤ k := by exact_mod_cast h
    exact ⟨by linarith,fun h' => (not_lt_of_ge h h').elim⟩

/-- The crossing site's capped comparison remains strictly cheaper
than any rival costing at least c. -/
lemma crossing {u y v : ℝ} (hu : |u| ≤ 1/20)
    (hy : y ≤ 0.31 + u^2/25) (hv : 0.34 ≤ v) : y < v := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hs
  linarith

end AppendixC.Source
