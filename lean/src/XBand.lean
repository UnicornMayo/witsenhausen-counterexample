import EScalarSquare
import EWitness
import EReferenceBox

/-! Feasibility of the reference switches on the entire closed comparison
square. No existence assumption about a sender or an actual pair is needed. -/
noncomputable section
namespace AppendixE.Exact.Square.Band
open Set Real End.Ref Price
set_option maxHeartbeats 2200000
variable {e : Edge} {f : Face} {t : ℝ} {c : Cuts}

/-- Recover the variable lower spacing from the lower normalized coordinate. -/
theorem floor_le_gap (he : Band e) : e.floor ≤ e.d := by
  have hh := (le_div_iff₀ he.width).mp he.band.1
  unfold Edge.width Edge.center at hh
  linarith only [hh]

theorem gap_of_extreme (he : Band e) (hz : e.z ≤ 0 ∨ 10 ≤ e.z) : 5.8 ≤ e.d := by
  refine le_trans ?_ he.floor_le_gap
  unfold Edge.floor
  rcases hz with h|h
  · rw [max_eq_right h]
    norm_num
  · have hp := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 0.6 by norm_num)
      (le_max_right e.z 0)) (sub_nonneg.mpr h)
    linarith only [hp]

/-- An interval bound for arbitrary switch triples in the box. -/
theorem cuts_range (he : Band e) (hc : e.Box c) : ∀ i, c i ∈ Ioo (-50) 50 := by
  intro i
  have hd := he.gap
  unfold Edge.d at hd
  have hh := hc i
  fin_cases i
  · change c 0 ∈ Ioo (-50) 50
    change c 0 ∈ Icc (e.z-4.4) (e.z-1.90) at hh
    exact ⟨by linarith only [he.mean.1,hh.1],by linarith only [he.mean.2,hh.2]⟩
  · change c 1 ∈ Ioo (-50) 50
    obtain ⟨hl,hu⟩ := hc.middle
    unfold Edge.mid Edge.d at hu
    exact ⟨by linarith only [hl],by linarith only [he.mean.2,hd.2,hu]⟩
  · change c 2 ∈ Ioo (-50) 50
    change c 2 ∈ Icc (e.w+2.16) (e.w+4.81) at hh
    exact ⟨by linarith only [he.mean.1,hd.1,hh.1],by linarith only [he.mean.2,hd.2,hh.2]⟩

/-- Rationalize the difference of the radii before bounding the two factors. -/
private theorem radii {k m : ℝ} (h : |e.z+e.w| ≤ k) (hb : |13.6-e.d| ≤ m) :
    |R e.z - R (-e.w)| ≤ k*m*25/(2*106^2) := by
  let u := Ref.f ((e.z+6.8)*5/106)
  let v := Ref.f ((-e.w+6.8)*5/106)
  have hu : 1 ≤ u := by
    have ht := floor e.z
    rw [radius_eq,Ref.R] at ht
    unfold u
    linarith
  have hv : 1 ≤ v := by
    have ht := floor (-e.w)
    rw [radius_eq,Ref.R] at ht
    unfold v
    linarith
  have hh : (u-v)*(u+v)=(e.z+e.w)*(13.6-e.d)*25/106^2 := by
    rw [mul_comm,← sq_sub_sq]
    unfold u v Edge.d
    rw [Ref.fsq,Ref.fsq]
    ring
  have hf := congrArg abs hh
  rw [abs_mul,abs_of_pos (show 0 < u+v by linarith),abs_div,abs_mul,abs_mul,
    abs_of_pos (show (0:ℝ) < 25 by norm_num),abs_of_pos (show (0:ℝ) < 106^2 by norm_num)] at hf
  have ha : R e.z - R (-e.w) = u-v := by
    rw [radius_eq,radius_eq,Ref.R,Ref.R,add_sub_add_left_eq_sub]
  rw [ha]
  linarith only [hf,mul_le_mul h hb (abs_nonneg _) ((abs_nonneg _).trans h),
    mul_le_mul_of_nonneg_left (show 2 ≤ u+v by linarith) (abs_nonneg (u-v))]

private theorem outer_radii (he : Band e) :
    |R e.z - R (-e.w)| ≤ 42.26*7.8*25/(2*106^2) := by
  have hd := he.gap
  unfold Edge.d at hd
  rcases _root_.le_total e.z 10 with hz|hz
  · refine (radii (e:=e) (k:=28.26) (m:=7.93) ?_ ?_).trans (by norm_num)
    · exact abs_le.mpr ⟨by linarith only [hd.1,he.mean.1],by linarith only [hd.2,hz]⟩
    · exact abs_le.mpr ⟨by linarith only [he.gap.2],by linarith only [he.gap.1]⟩
  · apply radii
    · exact abs_le.mpr ⟨by linarith only [hd.1,hz],by linarith only [he.mean.2,hd.2]⟩
    · exact abs_le.mpr ⟨by linarith only [he.gap.2],
        by linarith only [he.gap_of_extreme (.inr hz)]⟩

theorem reference_offsets (he : Band e) (hf : f.Valid e)
    (ht : |t| ≤ if f = .inner then 0.025 else 0.17) :
    |reference e t f 1-e.mid| ≤ 0.60 ∧ -0.96 ≤ reference e t f 1 := by
  have hd := he.gap
  have hz := he.mean
  have hh : reference e t f 1-e.mid = (R e.z-R (-e.w))/2 - 9/4*(t-f.rate) := by
    change (right e.z+left e.w)/2-9/4*(t-f.rate)-e.mid=_
    unfold right left Edge.mid Edge.d
    ring
  unfold Edge.d at hd
  by_cases hb : f = .inner
  · subst f
    rw [ite_eq_left rfl] at ht
    have hn : e.z ≤ 0 := hf.2
    have hhgap := he.gap_of_extreme (.inl hn)
    have hu := abs_le.mp (radii (e:=e) (k:=8.26) (m:=7.8)
      (abs_le.mpr ⟨by linarith [hz.1,hd.1],by linarith [hd.2]⟩)
      (abs_le.mpr ⟨by linarith only [he.gap.2],by linarith only [hhgap]⟩))
    unfold Edge.d at hhgap
    have h0 : Face.inner.rate = 0 := rfl
    rw [h0] at hh
    have ha : |reference e t .inner 1-e.mid| ≤ 0.10 :=
      abs_le.mpr ⟨by linarith [hu.1,(abs_le.mp ht).2],by linarith [hu.2,(abs_le.mp ht).1]⟩
    refine ⟨ha.trans (by norm_num),?_⟩
    unfold Edge.mid Edge.d at ha
    linarith [hz.1,hd.1,(abs_le.mp ha).1]
  rw [ite_eq_right hb] at ht
  have hl : 0 ≤ e.z := by cases f <;> first | contradiction | exact hf.1
  have hr : f.rate ∈ Icc (0:ℝ) 0.014 := by cases f <;> norm_num [Face.rate]
  have hu := abs_le.mp (outer_radii he)
  have ha : |reference e t f 1-e.mid| ≤ 0.60 :=
    abs_le.mpr ⟨by linarith [hu.1,(abs_le.mp ht).2,hr.1],by linarith [hu.2,(abs_le.mp ht).1,hr.2]⟩
  refine ⟨ha,?_⟩
  unfold Edge.mid Edge.d at ha
  linarith [hd.1,(abs_le.mp ha).1]

theorem reference_box (he : Band e) (hf : f.Valid e)
    (ht : |t| ≤ if f = .inner then 0.025 else 0.17) : e.Box (reference e t f) := by
  have hd := he.gap
  have hz := he.mean
  obtain ⟨hh,hq⟩ := reference_offsets he hf ht
  unfold Edge.d at hd
  intro i
  fin_cases i
  · change left e.z ∈ Icc (e.z-4.4) (e.z-1.90)
    have hu := Rsmall (y:=-e.z) (abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩)
    unfold left
    exact ⟨by linarith,by linarith [floor (-e.z)]⟩
  · change max (-0.96) (max (e.z+1.90) (max (e.w-4.81) (e.mid-0.60))) ≤ reference e t f 1 ∧
      reference e t f 1 ≤ min 21.81 (min (e.z+4.81) (min (e.w-1.90) (e.mid+0.60)))
    simp only [max_le_iff,le_min_iff]
    unfold Edge.mid Edge.d at hh ⊢
    obtain ⟨hh₁,hh₂⟩ := abs_le.mp hh
    exact ⟨⟨hq,by linarith [hd.1],by linarith [hd.2],by linarith⟩,
      by linarith [hz.2,hd.2],by linarith [hd.2],by linarith [hd.1],by linarith⟩
  change right e.w ∈ Icc (e.w+2.16) (e.w+4.81)
  have hu := Rsmall (y:=e.w) (abs_le.mpr
    ⟨by linarith [hz.1,hd.1],by linarith [hz.2,hd.2]⟩)
  unfold right
  exact ⟨by linarith [floor e.w],by linarith⟩

/-- The exact witness polynomial works on every comparison face, including
both one-sided choices at zero. -/
theorem witness_box (he : Band e) (hf : f.Valid e) :
    e.Box (reference e (witness e f) f) := by
  apply reference_box he hf
  unfold witness
  split
  · linarith only [slopeCap0 (Face.domain hf) e.Y]
  linarith only [slopeCap1 (Face.domain hf) e.Y]

#print axioms witness_box
#print axioms cuts_range
end AppendixE.Exact.Square.Band
