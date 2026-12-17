import DPassing

/-! Reverse one common grid rounding and the inward comparison-site
shift. For a pair on one side the inner shift controls the lower bound.
For a pair spanning the origin both shifts enlarge the gap. -/
noncomputable section
namespace AppendixD.Passing
open AppendixA AppendixB Set
set_option maxHeartbeats 1200000

variable {x y z w a b h ξ : ℝ} {i j : ℤ} {g : ℝ → ℝ} {A : Bool}

structure Point (x z : ℝ) (i : ℤ) : Prop where
  inward : z ∈ uIcc x 0
  small : |x-z| < 0.15
  relative : |x-z| ≤ |z|/76
  near : |(i:ℝ)/20-z| < 1/20

theorem point (hs : Site g x A z ξ) (hn : |(i:ℝ)/20-z| < 1/20) : Point x z i :=
  ⟨hs.shift.1,hs.displacement,hs.shift.2.2,hn⟩

theorem Point.pos (hp : Point x z i) (hx : 0 ≤ x) :
    0 ≤ z ∧ z ≤ x ∧ x-z ≤ x/76 := by
  have hh := hp.inward
  rw [uIcc_of_ge hx] at hh
  have ht := hp.relative
  rw [abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr hh.2)] at ht
  exact ⟨hh.1,hh.2,by linarith [hh.2]⟩

theorem Point.flip (hp : Point x z i) : Point (-x) (-z) (-i) := by
  refine ⟨?_,?_,?_,?_⟩
  · rcases mem_uIcc.mp hp.inward with hh|hh
    · exact mem_uIcc.mpr (.inr ⟨by linarith [hh.2],by linarith [hh.1]⟩)
    exact mem_uIcc.mpr (.inl ⟨by linarith [hh.2],by linarith [hh.1]⟩)
  · rw [neg_sub_neg,abs_sub_comm]; exact hp.small
  · rw [neg_sub_neg,abs_sub_comm,abs_neg]; exact hp.relative
  rw [Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm]
  exact hp.near

theorem Point.upper (hp : Point x z i) {k : ℤ} (hx : x ≤ (k:ℝ)/20) (hk : 0 ≤ k) :
    i ≤ k := by
  have hz : z ≤ (k:ℝ)/20 := le_trans hp.inward.2 (max_le hx (by positivity))
  by_contra! hh
  have hi : (k:ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
  linarith only [(abs_lt.mp hp.near).2,hz,hi]

theorem Point.nonneg (hp : Point x z i) (hx : 0 ≤ x) : 0 ≤ i := by
  have hh := hp.flip.upper (k:=0) (by simpa using hx) le_rfl
  omega

theorem Edge.flip (he : Edge z w i j a b) : Edge (-w) (-z) (-j) (-i) b a := by
  refine ⟨by simpa only [neg_sub_neg] using he.sep,?_,he.backward,?_⟩
  · simpa only [Int.cast_neg,neg_sub_neg] using he.gap
  simpa only [neg_neg] using he.forward

theorem Edge.lower (he : Edge z w i j a b) {k : ℤ} (hk : k ≤ j-i) :
    ((k:ℝ)-1)/20 < w-z := by
  have hh : (k:ℝ) ≤ (j:ℝ)-(i:ℝ) := by exact_mod_cast hk
  linarith only [hh,(abs_lt.mp he.gap).1]

theorem Edge.upper (he : Edge z w i j a b) {k : ℤ} (hk : j-i ≤ k) :
    w-z < ((k:ℝ)+1)/20 := by
  have hh : (j:ℝ)-(i:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [hh,(abs_lt.mp he.gap).2]

theorem Rows.flip (h : Rows (-y) (-x) b a) : Rows x y a b := by
  constructor
  · intro h₁ h₂
    obtain ⟨hl,hu,hb,ha⟩ := h.zero (by linarith) (by linarith)
    exact ⟨by linarith,by linarith,ha,hb⟩
  · intro h₁ h₂
    obtain ⟨hl,hu,hb,ha⟩ := h.mid (by linarith) (by linarith)
    exact ⟨by linarith,by linarith,ha,hb⟩
  · intro h₁ h₂
    obtain ⟨hl,hu,hb,ha⟩ := h.six (by linarith) (by linarith)
    exact ⟨by linarith,by linarith,ha,hb⟩
  intro h₁ h₂
  obtain ⟨hl,hu,hb,ha⟩ := h.outer (by linarith) (by linarith)
  exact ⟨by linarith,by linarith,ha,hb⟩

theorem crossing (hx : Point x z i) (hy : Point y w j) (he : Edge z w i j a b)
    (hx' : x ≤ 0) (hy' : 0 ≤ y) : Rows x y a b := by
  have hi := hx.flip.nonneg (by linarith)
  have hj := hy.nonneg hy'
  obtain ⟨_,_,_,hs,hb,ht⟩ := he.forward (by omega) hj
  have ha := (he.backward (by omega) hi).2.2.2.2.1 (by omega)
  have hd := he.lower (hs (by omega)).1
  have hu := he.upper (ht (by omega))
  norm_num at hd hu
  have hz := hx.inward
  have hw := hy.inward
  rw [uIcc_of_le hx'] at hz
  rw [uIcc_of_ge hy'] at hw
  have hl : 6.10 < y-x := by linarith only [hd,hz.1,hw.2]
  have hh : y-x < 7 := by
    have hl' := hx.relative
    have hr' := hy.relative
    rw [abs_of_nonpos (sub_nonpos.mpr hz.1),abs_of_nonpos hz.2] at hl'
    rw [abs_of_nonneg (sub_nonneg.mpr hw.2),abs_of_nonneg hw.1] at hr'
    linarith only [hu,hl',hr']
  have hb' := hb (by omega)
  constructor <;> intro _ _ <;> exact ⟨by linarith only [hl],by linarith only [hh],
    by linarith only [ha],by linarith only [hb']⟩

theorem directed (hx : Point x z i) (hy : Point y w j) (he : Edge z w i j a b)
    (hx' : 0 < x) (hy' : 0 ≤ y) (ha : |x| ≤ 10.90 → a ≤ 0.11) :
    Rows x y a b := by
  have hj := hy.nonneg hy'
  have hb := hx.pos hx'.le
  have hc := hy.pos hy'
  have hs : w-z-x/76 ≤ y-x := by linarith only [hb.2.2,hc.2.1]
  have hS : y-x < w-z+0.15 := by linarith only [hb.2.1,(abs_lt.mp hy.small).2]
  have hL (hh : x ≤ 7.50) : a ≤ 0.11 :=
    ha (abs_le.mpr ⟨by linarith,by linarith⟩)
  constructor
  · intro h _
    exact (hx'.not_ge h).elim
  · intro h _
    have hi := hx.upper (k:=95) (by push_cast; linarith) (by norm_num)
    obtain ⟨_,_,_,hs',ht,_⟩ := he.forward (by omega) hj
    obtain ⟨hl,hu,_⟩ := hs' (by omega)
    have hlo := he.lower hl
    have hup := he.upper hu
    norm_num at hlo hup
    exact ⟨by linarith only [hlo,hs,h],by linarith only [hup,hS],hL (by linarith),ht hi⟩
  · intro h _
    have hi := hx.upper (k:=120) (by push_cast; linarith) (by norm_num)
    obtain ⟨hl,hu,hr⟩ := (he.forward (by omega) hj).2.2.2.1 hi
    have hlo := he.lower hl
    have hup := he.upper hu
    norm_num at hlo hup
    exact ⟨by linarith only [hlo,hs,h],by linarith only [hup,hS],
      by linarith only [hL (by linarith)],hr⟩
  intro h _
  have hi := hx.upper (k:=150) (by push_cast; linarith) (by norm_num)
  obtain ⟨hl,hu,hr,_⟩ := he.forward hi hj
  have hlo := he.lower hl
  have hup := he.upper hu
  norm_num at hlo hup
  exact ⟨by linarith only [hlo,hs,h],by linarith only [hup,hS],
    by linarith only [hL h],hr⟩

theorem rows {g : ℝ → ℝ} {x y z w ξ η : ℝ} {A B : Bool} {i j : ℤ}
    (hx : Site g x A z ξ) (hy : Site g y B w η)
    (h₁ : |(i:ℝ)/20-z| < 1/20) (h₂ : |(j:ℝ)/20-w| < 1/20)
    (he : Edge z w i j (risk g x) (risk g y))
    (h₃ : |x| ≤ 10.90 → risk g x ≤ 0.11)
    (h₄ : |y| ≤ 10.90 → risk g y ≤ 0.11) : Rows x y (risk g x) (risk g y) := by
  have hp := point hx h₁
  have hq := point hy h₂
  have hh : x < y := by
    have hd := he.lower he.sep
    norm_num at hd
    linarith only [hd,(abs_lt.mp hp.small).2,(abs_lt.mp hq.small).1]
  rcases le_or_gt x 0 with hl|hl
  · rcases le_or_gt 0 y with hr|hr
    · exact crossing hp hq he hl hr
    exact Rows.flip (directed hq.flip hp.flip he.flip (by linarith) (by linarith)
      (fun h => h₄ (by rwa [abs_neg] at h)))
  exact directed hp hq he hl (hl.trans hh).le h₃

#print axioms rows
end AppendixD.Passing
