import EPenalty

/-! A list index counts actual occurrences. In particular at a central
mean of zero the two outward incidences are distinct even if equal. -/
noncomputable section
namespace AppendixE
open Ref Set
set_option maxHeartbeats 1800000

structure Edge where
  p : ℝ
  q : ℝ
  s : ℝ
  z : ℝ
  w : ℝ

def Edge.d (e : Edge) := e.w-e.z
def Edge.mid (e : Edge) := e.z+e.d/2
def Edge.density (e : Edge) := D e.z e.d
def Edge.penalty (e : Edge) := pen e.z e.d
def Edge.base (e : Edge) := e.density * sigma e.z
def Edge.square (e : Edge) := 0.068 * e.density * (e.d - delta e.z)^2
def Edge.diff (e : Edge) := e.density * (e.d - ref e.mid)^2

structure Within (e : Edge) : Prop where
  mean : e.z ∈ Icc (-3.75) 17
  gap : e.d ∈ Icc 5.8 8.26
  short : e.d ≤ 6.4 → e.z ≤ 12

inductive Sequence : ℝ → List Edge → Prop where
  | stop {z : ℝ} (final : 7.30 ≤ z) : Sequence z []
  | step {e : Edge} {l : List Edge} (bound : Within e) (tail : Sequence e.w l) :
    Sequence e.z (e :: l)

variable {z : ℝ} {l r : List Edge} {e : Edge}

theorem Sequence.cons (h : Sequence z l) (hz : z < 7.30) :
    ∃ a t, l = a :: t ∧ a.z = z ∧ Within a ∧ Sequence a.w t := by
  cases h with
  | stop ht => exact (hz.not_ge ht).elim
  | step hb ht => exact ⟨_,_,rfl,rfl,hb,ht⟩

theorem Sequence.all (h : Sequence z l) : ∀ a ∈ l, Within a := by
  induction h with
  | stop _ => simp
  | step hb _ ih => exact List.forall_mem_cons.mpr ⟨hb,ih⟩

theorem Within.small (h : Within e) : |e.z| ≤ 17 :=
  abs_le.mpr ⟨by linarith [h.mean.1],h.mean.2⟩

theorem Edge.weight (e : Edge) : 0 < e.density := D_pos _ _

theorem Within.penalty (h : Within e) : e.square ≤ e.penalty := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coeff_lower h.small)
    e.weight.le) (sq_nonneg _)

theorem Edge.square_nonneg (e : Edge) : 0 ≤ e.square :=
  mul_nonneg (mul_nonneg (by norm_num) e.weight.le) (sq_nonneg _)

theorem Within.base (h : Within e) : 0 ≤ e.base :=
  mul_nonneg e.weight.le (sigma_pos h.small)

theorem Edge.estimate (e : Edge) :
    0.068 * e.diff ≤ (1+5/106)^2 * e.square := by
  have hp := pow_le_pow_left₀ (abs_nonneg _) (comparison e.z e.d) 2
  rw [sq_abs,mul_pow,sq_abs] at hp
  unfold Edge.diff Edge.square Edge.mid
  linarith only [mul_le_mul_of_nonneg_left hp e.weight.le]

def total (f : Edge → ℝ) (xs : List Edge) := (xs.map f).sum
@[simp] theorem total_nil (f : Edge → ℝ) : total f [] = 0 := by simp [total]
@[simp] theorem total_cons (f : Edge → ℝ) (a : Edge) (t : List Edge) :
    total f (a::t) = f a + total f t := by simp [total]
@[simp] theorem total_append (f : Edge → ℝ) (l r : List Edge) :
    total f (l++r) = total f l + total f r := by simp [total]

theorem total_nonneg {f : Edge → ℝ} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ total f l := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    rw [total_cons]
    exact add_nonneg (List.forall_mem_cons.mp h).1
      (ih (List.forall_mem_cons.mp h).2)

theorem total_mono {f g : Edge → ℝ} (h : ∀ a ∈ l, f a ≤ g a) : total f l ≤ total g l := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    rw [total_cons,total_cons]
    exact add_le_add (List.forall_mem_cons.mp h).1 (ih (List.forall_mem_cons.mp h).2)

theorem le_total {f : Edge → ℝ} (h : ∀ a ∈ l, 0 ≤ f a) (he : e ∈ l) : f e ≤ total f l := by
  induction l with
  | nil => simp at he
  | cons _ _ ih =>
    rw [total_cons]
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    rcases List.mem_cons.mp he with rfl|hp
    · exact le_add_of_nonneg_right (total_nonneg ht)
    exact (ih ht hp).trans (le_add_of_nonneg_left ha)

theorem total_diff (l : List Edge) :
    0.068 * total Edge.diff l ≤ (1+5/106)^2 * total Edge.square l := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    rw [total_cons,total_cons]
    linarith only [a.estimate,ih]

def Long (l : List Edge) := ∀ a ∈ l, 6.4 < a.d ∧ a.penalty < allowance

theorem Long.tail (h : Long (e::l)) : Long l := (List.forall_mem_cons.mp h).2

theorem Long.on_edge (h : Long (e::l)) : 6.4 < e.d ∧ e.penalty < allowance :=
  (List.forall_mem_cons.mp h).1

theorem Long.exchange (h : Long (l++r)) : Long (r++l) := by
  intro a ha
  exact h a (List.mem_append.mpr (List.mem_append.mp ha).symm)

theorem Sequence.left {b : ℝ} (hb : b ∈ Icc 0 3.75) (h : Sequence (-b) l)
    (hc : Long l) :
    ∃ a t, l = a::t ∧ a.z = -b ∧ a.d ∈ Ioo 6.46 6.59 ∧ Sequence a.w t := by
  obtain ⟨a,t,rfl,he,ha,ht⟩ := h.cons (by linarith [hb.1])
  obtain ⟨hd,hp⟩ := hc.on_edge
  unfold Edge.penalty at hp
  rw [he] at hp
  exact ⟨_,_,rfl,he,first_left hb ⟨hd.le,ha.gap.2⟩ hp,ht⟩

theorem Sequence.right {b : ℝ} (hb : b ∈ Icc 0 3.75) (h : Sequence b l)
    (hc : Long l) :
    ∃ a t, l = a::t ∧ a.z = b ∧ a.d < 6.70 ∧ Sequence a.w t := by
  obtain ⟨a,t,rfl,he,ha,ht⟩ := h.cons (by linarith [hb.2])
  obtain ⟨hd,hp⟩ := hc.on_edge
  unfold Edge.penalty at hp
  rw [he] at hp
  exact ⟨_,_,rfl,he,first_right hb ⟨hd.le,ha.gap.2⟩ hp,ht⟩

theorem Sequence.first (hs : |z| ≤ 3.75) (h : Sequence z l) (hc : Long l) :
    ∃ a t, l = a::t ∧ a.z = z ∧ a.d < 6.70 ∧ (z ≤ 0 → a.d ∈ Ioo 6.46 6.59) := by
  rcases lt_or_ge 0 z with hz|hz
  · obtain ⟨a,t,he,ha,hd,_⟩ := h.right ⟨hz.le,(abs_le.mp hs).2⟩ hc
    exact ⟨a,t,he,ha,hd,fun he => (hz.not_ge he).elim⟩
  have hh : Sequence (- -z) l := by simpa
  obtain ⟨a,t,he,ha,hd,_⟩ := hh.left ⟨by linarith,by linarith [(abs_le.mp hs).1]⟩ hc
  exact ⟨a,t,he,by simpa using ha,by linarith [hd.2],fun _ => hd⟩

#print axioms Sequence.first
end AppendixE
