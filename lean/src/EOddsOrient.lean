import EOddsPieces
import EOddsFactors

/-! Physical groups in the two outward orientations. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real Set End.Ref Rank
set_option maxHeartbeats 2500000

def leftSide (e : Edge) (c : Cuts) (d₀ : ℝ) : Local :=
  ⟨e.z,e.d,logRatio c,c 0,c 1,actualK e c,sigma d₀ e.d (logRatio c)⟩
def rightSide (e : Edge) (c : Cuts) (d₀ : ℝ) : Local :=
  ⟨-e.w,e.d,-logRatio c,-(c 2),-(c 1),actualK e c,sigma d₀ e.d (logRatio c)⟩

variable {e : Edge} {c : Cuts} {d₀ d₁ Z l h a b i j u' v' : ℝ}

structure SwitchBox (e : Edge) (c : Cuts) : Prop where
  first : e.z-c 0 ∈ Icc 1.9 4.4
  last : c 2-e.w ∈ Icc 2.16 4.81
  left : c 1-e.z ∈ Icc 1.9 4.81
  right : e.w-c 1 ∈ Icc 1.9 4.81
  middle : c 1-e.z ∈ Icc (e.d/2-0.6) (e.d/2+0.6)

theorem switch_box (hc : e.Box c) : SwitchBox e c := by
  have hp : c 0 ∈ Icc (e.z-4.4) (e.z-1.90) := hc 0
  have hs : c 2 ∈ Icc (e.w+2.16) (e.w+4.81) := hc 2
  have hq := hc 1
  change max (-0.96) (max (e.z+1.90) (max (e.w-4.81) (e.mid-0.60))) ≤ c 1 ∧
    c 1 ≤ min 21.81 (min (e.z+4.81) (min (e.w-1.90) (e.mid+0.60))) at hq
  simp only [max_le_iff,le_min_iff,Edge.mid,Edge.d] at hq
  constructor <;> constructor <;> (try unfold Edge.d) <;> linarith only [hp.1,hp.2,hs.1,hs.2,hq]

theorem sides_regular (he : Physical e) (hc : e.Box c) (hp : 0 < d₀) :
    (leftSide e c d₀).Regular ∧ (rightSide e c d₀).Regular := by
  have hw := switch_box hc
  obtain ⟨hz,hz'⟩ := mean_range e he
  have h₀ : 0 < e.d := by linarith only [he.1.within.gap.1]
  have hκ : 0 < actualK e c := massK_pos h₀
    (sub_pos.mpr (stateLaw.strict hc.ordered.1)) (sub_pos.mpr (stateLaw.strict hc.ordered.2))
  have hσ := sigma_pos h₀ hp (logRatio c)
  have hf : e.z-c 0 ∈ Icc 1.9 4.81 := ⟨hw.first.1,hw.first.2.trans (by norm_num)⟩
  have hl : -e.w- -(c 2) ∈ Icc 1.9 4.81 := by
    constructor <;> linarith only [hw.last.1,hw.last.2]
  have hr : -(c 1)- -e.w ∈ Icc 1.9 4.81 := by
    constructor <;> linarith only [hw.right.1,hw.right.2]
  exact ⟨⟨hz,he.1.within.gap.1,he.1.within.gap.2,hf,hw.left,hκ,hσ⟩,
    ⟨hz',he.1.within.gap.1,he.1.within.gap.2,hl,hr,hκ,hσ⟩⟩

theorem shape (he : Physical e) (hc : e.Box c)
    (hz : Zone e c d₀ d₁ Z l h a b i j u' v') (hh : 0 ≤ Z) :
    let z := max (-3.75) (a-d₁/2-0.6)
    let M := max 0 (0.06*Z-0.08*d₀)
    let d := (leftSide e c d₀)
    let r := (rightSide e c d₀)
    let A := min (0.08*z) (0.14*z)
    let B := 0.14*Z
    let C := -min 2.91 (0.14*(Z+d₁))
    let D := -0.08*(a+d₀/2-0.6)
    d.t d.p ∈ Icc (0.036*(A-4.4)) (0.036*(B-1.9)) ∧
    d.t d.q ∈ Icc (0.036*(A+d₀/2-0.6)) (0.036*(B+d₁/2+0.6)) ∧
    r.t r.p ∈ Icc (0.036*(C-4.81)) (0.036*(D-2.16)) ∧
    r.t r.q ∈ Icc (0.036*(C+d₀/2-0.6)) (0.036*(D+d₁/2+0.6)) ∧
    v e.z (c 1)+v (-e.w) (-(c 1)) ≤ 0.036*(d₁+M) := by
  dsimp only [leftSide,rightSide,Local.t]
  have hw := switch_box hc
  obtain ⟨hy,hr⟩ := mean_range e he
  have hd := hz.spacing
  have hu := hw.middle
  have hq := hz.shared
  have hv := he.1.within.mean
  have hmin := he.1.within.gap.1
  have ht := hz.first
  unfold Edge.d at hd hu hmin
  have hl : max (-3.75) (a-d₁/2-0.6) ≤ e.z :=
    max_le hv.1 (by linarith only [hu.2,hq.1,hd.2])
  have hpos : 0 ≤ e.w := by linarith only [hv.1,hmin]
  have hf := Shape.centered hy
  have hb := Shape.centered hr
  have ha : min (0.08*max (-3.75) (a-d₁/2-0.6)) (0.14*max (-3.75) (a-d₁/2-0.6)) ≤
      e.z-End.Ref.b e.z := (min_le_min (by linarith only [hl]) (by linarith only [hl])).trans hf.near
  have hb₁ : e.z-End.Ref.b e.z ≤ 0.14*Z := hf.far.trans
    (max_le (by linarith only [ht,hh]) (by linarith only [ht]))
  have hb₂ : -min 2.91 (0.14*(Z+d₁)) ≤ -e.w-End.Ref.b (-e.w) := by
    rw [neg_le]
    apply le_min ((abs_le'.mp hb.size).2)
    have hm := hb.near
    rw [min_eq_right (by linarith only [hpos])] at hm
    linarith only [hm,ht,hd.2]
  have hb₃ : -e.w-End.Ref.b (-e.w) ≤ -0.08*e.w :=
    hb.far.trans (max_le (by linarith) (by linarith only [hpos]))
  have hb₄ : -e.w-End.Ref.b (-e.w) ≤ -0.08*(a+d₀/2-0.6) := by
    linarith only [hb₃,hq.1,hu.2,hd.1]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  all_goals try linarith only [ha,hb₁,hb₂,hb₄,hw.first.1,hw.first.2,hw.last.1,hw.last.2,
    hd.1,hd.2,hu.1,hu.2]
  have hk := abs_le.mp (k_bound hy)
  have hk' := abs_le.mp (k_bound hr)
  have hkp : 0 ≤ k e.z := by unfold k; exact div_nonneg (by norm_num) (by linarith only [stiffness26 hy])
  have hkp' : 0 ≤ k (-e.w) := by unfold k; exact div_nonneg (by norm_num) (by linarith only [stiffness26 hr])
  have hM := le_max_left (0:ℝ) (0.06*Z-0.08*d₀)
  have hM' := le_max_right (0:ℝ) (0.06*Z-0.08*d₀)
  have hL := hw.left.1
  have hdist : e.z-End.Ref.b e.z ≤ 0.08*e.z+0.06*Z := hf.far.trans
    (max_le (by linarith only [hh]) (by linarith only [ht]))
  unfold v
  rcases _root_.le_total 0 (c 1-End.Ref.b e.z) with h₁|h₁ <;>
    rcases _root_.le_total 0 (-(c 1)-End.Ref.b (-e.w)) with h₂|h₂
  · linarith only [mul_le_mul_of_nonneg_right hk.2 h₁,mul_le_mul_of_nonneg_right hk'.2 h₂,
      hdist,hb₃,hd.1,hd.2,ht,hM']
  ·
    have hj : c 1-End.Ref.b e.z ≤ d₁ := by
      rcases _root_.le_total 0 e.z with hy'|hy'
      · have hk'' := hf.far
        rw [max_eq_right (by linarith only [hy'])] at hk''
        by_cases hs : e.d ≤ 6.4
        · have hh' := he.1.within.short hs
          linarith only [hk'',hh',hu.2,hmin,hd.2]
        unfold Edge.d at hs
        linarith only [hk'',hv.2,hu.2,hs,hd.2]
      have hk'' := hf.far
      rw [max_eq_left (by linarith only [hy'])] at hk''
      linarith only [hk'',hy',hu.2,hmin,hd.2]
    linarith only [mul_le_mul_of_nonneg_right hk.2 h₁,mul_nonpos_of_nonneg_of_nonpos hkp' h₂,hj,hM]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hkp h₁,mul_le_mul_of_nonneg_right hk'.2 h₂,
      hb₃,hpos,hL,hM,hd.2]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hkp h₁,mul_nonpos_of_nonneg_of_nonpos hkp' h₂,
    hmin,hM,hd.2]

#print axioms shape
end AppendixE.Odds.Arc
