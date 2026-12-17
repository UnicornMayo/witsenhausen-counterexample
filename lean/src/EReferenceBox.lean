import EPrice
import ETrace

/-! Admissibility of the actual reference switches, including each
one-sided choice at zero. Only a coefficient norm of the proposed
initial gradient polynomial is needed. -/
noncomputable section
namespace AppendixE.Price
open Set Real End.Ref
set_option maxHeartbeats 2300000

theorem slope_bound {a : Sign.Grid} {d : ℕ} (x y : ℝ) :
    |Sign.surface x y 0 a / d| ≤ (Exact.tailError a []:ℝ)/d := by
  rw [abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  simpa only [Sign.surface,sub_zero] using Exact.tail_bound x y 0 a []

theorem Rsmall {y : ℝ} (h : |y+6.8| ≤ 33) : R y ≤ 4.4 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  have hp := Ref.fpos ((y+6.8)*5/106)
  have ht := Ref.fsq ((y+6.8)*5/106)
  rw [radius_eq,Ref.R]
  nlinarith only [hp,ht,he]

variable {e : Edge} {f : Face} {t : ℝ}

theorem radius_diff {k : ℝ} (he : Admissible e)
    (h : |e.z+e.w| ≤ k) : |R e.z - R (-e.w)| ≤ k*7.8*25/(2*106^2) := by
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
  have hb : |13.6-e.d| ≤ 7.8 := abs_le.mpr
    ⟨by linarith [he.within.gap.2],by linarith [he.within.gap.1]⟩
  have hf := congrArg abs hh
  rw [abs_mul,abs_of_pos (show 0 < u+v by linarith),abs_div,abs_mul,abs_mul,
    abs_of_pos (show (0:ℝ) < 25 by norm_num),abs_of_pos (show (0:ℝ) < 106^2 by norm_num)] at hf
  have ha : R e.z - R (-e.w) = u-v := by
    rw [radius_eq,radius_eq,Ref.R,Ref.R,add_sub_add_left_eq_sub]
  rw [ha]
  linarith only [hf,mul_le_mul h hb (abs_nonneg _) ((abs_nonneg _).trans h),
    mul_le_mul_of_nonneg_left (show 2 ≤ u+v by linarith) (abs_nonneg (u-v))]

theorem cut_offsets (he : Admissible e) (hf : f.Valid e)
    (ht : |t| ≤ if f = .inner then 0.025 else 0.17) :
    |reference e t f 1-e.mid| ≤ 0.60 ∧ -0.96 ≤ reference e t f 1 := by
  have hd := he.within.gap
  have hz := he.within.mean
  have hh : reference e t f 1-e.mid = (R e.z-R (-e.w))/2 - 9/4*(t-f.rate) := by
    change (right e.z+left e.w)/2-9/4*(t-f.rate)-e.mid=_
    unfold right left Edge.mid Edge.d
    ring
  unfold Edge.d at hd
  by_cases hb : f = .inner
  · subst f
    rw [ite_eq_left rfl] at ht
    have hn : e.z ≤ 0 := hf.2
    have hu := abs_le.mp (radius_diff (k:=8.26) he (abs_le.mpr
      ⟨by linarith [hz.1,hd.1],by linarith [hd.2]⟩))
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
  have hu := abs_le.mp (radius_diff (k:=42.26) he (abs_le.mpr
    ⟨by linarith [hd.1],by linarith [hz.2,hd.2]⟩))
  have ha : |reference e t f 1-e.mid| ≤ 0.60 :=
    abs_le.mpr ⟨by linarith [hu.1,(abs_le.mp ht).2,hr.1],by linarith [hu.2,(abs_le.mp ht).1,hr.2]⟩
  refine ⟨ha,?_⟩
  unfold Edge.mid Edge.d at ha
  linarith [hd.1,(abs_le.mp ha).1]

theorem admissible_reference (he : Admissible e) (hf : f.Valid e)
    (ht : |t| ≤ if f = .inner then 0.025 else 0.17) : e.Box (reference e t f) := by
  have hd := he.within.gap
  have hz := he.within.mean
  obtain ⟨hh,hq⟩ := cut_offsets he hf ht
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

#print axioms admissible_reference
end AppendixE.Price
