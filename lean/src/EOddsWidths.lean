import EOddsBounds

/-! Passage from the moving-cut box to the normalized masses.
Every estimate holds throughout the cut box, including the reference cuts. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixD.Force
set_option maxHeartbeats 2000000

variable {e : Edge} {c : Cuts} {a b i j u v l h d D Z r s t x y m n p q k : ℝ}

structure Widths (c : Cuts) (i j u v : ℝ) : Prop where
  pos : 0 < i
  pos' : 0 < j
  one : c 1-c 0 ∈ Icc i u
  two : c 2-c 1 ∈ Icc j v

structure Zone (e : Edge) (c : Cuts) (d D Z l h a b i j u v : ℝ) : Prop where
  spacing : e.d ∈ Icc d D
  first : e.z ≤ Z
  ratio : logRatio c ∈ Icc l h
  shared : c 1 ∈ Icc a b
  width : Widths c i j u v

theorem widths (hc : e.Box c) (hd : e.d ∈ Icc d D)
    (hi : 0 < i) (hj : 0 < j) (ha : i ≤ d/2+1.30) (hb : j ≤ d/2+1.56)
    (hu : D/2+5 ≤ u) (hv : D/2+5.41 ≤ v) :
    Widths c i j u v := by
  have hp : c 0 ∈ Icc (e.z-4.4) (e.z-1.90) := hc 0
  have hs : c 2 ∈ Icc (e.w+2.16) (e.w+4.81) := hc 2
  have hq := hc 1
  change max (-0.96) (max (e.z+1.90) (max (e.w-4.81) (e.mid-0.60))) ≤ c 1 ∧
    c 1 ≤ min 21.81 (min (e.z+4.81) (min (e.w-1.90) (e.mid+0.60))) at hq
  simp only [max_le_iff,le_min_iff,Edge.mid,Edge.d] at hq
  unfold Edge.d at hd
  refine ⟨hi,hj,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [hp.1,hp.2,hs.1,hs.2,hd.1,hd.2,hq.1.2.2.2,hq.2.2.2.2,ha,hb,hu,hv]

theorem middle_cap (hc : e.Box c) (hd : e.d ≤ D) (hz : e.z ≤ Z) :
    c 1 ≤ Z+D/2+0.60 := by
  have hq := hc.middle.2
  unfold Edge.mid at hq
  unfold Edge.d at hd hq
  linarith

def leftMass (c : Cuts) := G (c 1)-G (c 0)
def rightMass (c : Cuts) := G (c 2)-G (c 1)
theorem leftMass_eq (c : Cuts) :
    leftMass c = γ (c 1)*I (-(c 1)) (c 1-c 0) := by
  rw [backward,sub_sub_cancel,mul_div_cancel₀ _ (gamma_pos _).ne']
  rfl
theorem rightMass_eq (c : Cuts) :
    rightMass c = γ (c 1)*I (c 1) (c 2-c 1) := by
  rw [I,add_sub_cancel,mul_div_cancel₀ _ (gamma_pos _).ne']
  rfl

theorem ratio_eq (c : Cuts) :
    logRatio c = log (I (-(c 1)) (c 1-c 0) / I (c 1) (c 2-c 1)) := by
  change log (leftMass c/rightMass c) = _
  rw [leftMass_eq,rightMass_eq,mul_div_mul_left _ _ (gamma_pos _).ne']

namespace Widths
variable (hw : Widths c i j u v)
include hw

theorem lower (hq : a ≤ c 1) :
    log (I (-a) i / I a v) ≤ logRatio c := by
  rw [ratio_eq]
  have hh := hw.pos'.trans_le hw.two.1
  exact log_le_log (div_pos (I_pos hw.pos _) (I_pos (hh.trans_le hw.two.2) _))
    (div_le_div₀ (I_pos (hw.pos.trans_le hw.one.1) _).le ((I_anti hw.pos.le (neg_le_neg hq)).trans (I_mono _ hw.one.1))
      (I_pos hh _) ((I_anti hh.le hq).trans (I_mono _ hw.two.2)))

theorem upper (hq : c 1 ≤ b) :
    logRatio c ≤ log (I (-b) u / I b j) := by
  rw [ratio_eq]
  have hh := hw.pos.trans_le hw.one.1
  exact log_le_log (div_pos (I_pos hh _) (I_pos (hw.pos'.trans_le hw.two.1) _))
    (div_le_div₀ (I_pos (hh.trans_le hw.one.2) _).le ((I_anti hh.le (neg_le_neg hq)).trans (I_mono _ hw.one.2))
      (I_pos hw.pos' _) ((I_anti hw.pos'.le hq).trans (I_mono _ hw.two.1)))

theorem locate (hk : log (I (-a) u / I a j) < l) (hl : l ≤ logRatio c) : a < c 1 := by
  by_contra! he
  exact hk.not_ge (hl.trans (hw.upper he))

end Widths

theorem low {A B C D : ℝ} (ha : Box (-a) i m n p q) (hb : Box a v A B C D)
    (he : exp l ≤ t) (hn : 0 ≤ t) (ht : t*B < m) :
    l < log (I (-a) i/I a v) := by
  rw [lt_log_iff_exp_lt (div_pos (I_pos ha.len _) (I_pos hb.len _)),
    lt_div_iff₀ (I_pos hb.len _)]
  exact (mul_le_mul he hb.mass.2 (I_pos hb.len _).le hn).trans_lt (ht.trans_le ha.mass.1)

theorem high {A B C D : ℝ} (ha : Box (-b) u m n p q) (hb : Box b j A B C D)
    (he : t ≤ exp h) (hn : 0 ≤ t) (ht : n < t*A) :
    log (I (-b) u/I b j) < h := by
  rw [log_lt_iff_lt_exp (div_pos (I_pos ha.len _) (I_pos hb.len _)),
    div_lt_iff₀ (I_pos hb.len _)]
  exact ha.mass.2.trans_lt (ht.trans_le ((mul_le_mul_of_nonneg_left hb.mass.1 hn).trans
    (mul_le_mul_of_nonneg_right he (I_pos hb.len _).le)))

end AppendixE.Odds
