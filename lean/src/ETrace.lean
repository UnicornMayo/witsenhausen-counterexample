import EApproxRoot

/-! Explicit accounting of every coefficient discarded in the three
reduced tensors, including the mixed modes. -/
noncomputable section
namespace AppendixE.Exact
open Sign Cheb Set Ref
set_option maxHeartbeats 2500000

theorem sub_series (x : ℝ) (i : ℕ) (c b : Z) :
    series x i (Sign.add c (scale (-1) b)) = series x i c - series x i b := by
  have hn (t : Z) (j : ℕ) : series x j (scale (-1) t) = -series x j t := by
    induction t generalizing j with
    | nil => simp [scale,series]
    | cons a t ih =>
      change series x j ((-1*a)::scale (-1) t) = _
      rw [series,series,ih];push_cast;ring
  induction c generalizing b i with
  | nil => simp only [Sign.add,series,zero_sub,hn]
  | cons d t ih =>
    cases b with
    | nil => simp [scale,series,Sign.add]
    | cons a b =>
      change series x i (Sign.add (d::t) ((-1*a)::scale (-1) b)) = _
      rw [Sign.add,series,series,series,ih]
      push_cast
      ring

def tailError : Grid → Grid → ℕ
  | [], t => (t.map norm).sum
  | c::t, [] => norm c + tailError t []
  | a::s, b::t => norm (Sign.add a (scale (-1) b)) + tailError s t

theorem tail_bound (x y : ℝ) (i : ℕ) (p q : Grid) :
    |surface x y i p - surface x y i q| ≤ (tailError p q:ℝ) := by
  have ht (n : ℕ) (c : Z) : |series x 0 c*T n y| ≤ (norm c:ℝ) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bound _ _)).trans (series_bound _ _ _)
  induction p generalizing q i with
  | nil =>
    induction q generalizing i with
    | nil => simp [surface,tailError]
    | cons c t ih =>
      rw [surface,surface,zero_sub,abs_neg,tailError,List.map_cons,List.sum_cons,Nat.cast_add]
      have hh := ih (i+1)
      rw [surface,zero_sub,abs_neg,tailError] at hh
      exact (abs_add_le _ _).trans (add_le_add (ht _ _) hh)
  | cons a s ih =>
    cases q with
    | nil =>
      rw [surface,surface,sub_zero,tailError,Nat.cast_add]
      have hh := ih (i+1) []
      rw [surface,sub_zero] at hh
      exact (abs_add_le _ _).trans (add_le_add (ht _ _) hh)
    | cons b t =>
      rw [surface,surface,tailError,Nat.cast_add,add_sub_add_comm,← sub_mul,← sub_series]
      exact (abs_add_le _ _).trans (add_le_add (ht _ _) (ih _ _))

structure Raw where
  a : Z
  b : Z
  c : Z
  tail : Grid

def Raw.rows (p : Raw) : Grid := p.a::p.b::p.c::p.tail
def Raw.val (p : Raw) (x y : ℝ) := surface x y 0 p.rows / S
def A (f : Face) := coeff f * sq (width f)
def offset (f : Face) (t : Z) := base f + A f * (sq (ofCheb t S)+rat 1 2)
def slope (f : Face) (t : Z) := rat (-2)* A f * ofCheb t S
def quadratic (f : Face) := A f * rat 1 2

def R0 (p q : Raw) (f : Face) (t : Z) (k : ℕ) :=
  ofCheb p.a S - ofCheb q.a S - rat k S - offset f t
def R1 (p q : Raw) (f : Face) (t : Z) := ofCheb p.b S - ofCheb q.b S - slope f t
def R2 (p q : Raw) (f : Face) := ofCheb p.c S - ofCheb q.c S - quadratic f

structure Check (p q : Raw) (f : Face) (t : Z) (err k n₀ n₁ n₂ : ℕ) : Prop where
  first : ∀ x ∈ Icc (-1:ℝ) 1, |atX x (R0 p q f t k)| ≤ (n₀:ℝ)/S
  second : ∀ x ∈ Icc (-1:ℝ) 1, |atX x (R1 p q f t)| ≤ (n₁:ℝ)/S
  third : ∀ x ∈ Icc (-1:ℝ) 1, |atX x (R2 p q f)| ≤ (n₂:ℝ)/S
  budget : S+10^13*(err+n₀+n₁+n₂+tailError p.tail q.tail) ≤ 10^13*k

variable {p q : Raw} {f : Face} {e : Edge} {t : Z} {err k n₀ n₁ n₂ : ℕ}

theorem arrange {x y : ℝ} (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) :
    p.val x y - q.val x y =
      (k:ℝ)/S + atX x (offset f t) + atX x (slope f t)*y + atX x (quadratic f)*T 2 y +
      (atX x (R0 p q f t k)+atX x (R1 p q f t)*T 1 y+atX x (R2 p q f)*T 2 y) +
      (surface x y 3 p.tail - surface x y 3 q.tail)/S := by
  unfold Raw.val Raw.rows R0 R1 R2
  simp only [surface,zero,one hy,at_minus,at_cheb hx,at_rat,Int.cast_natCast]
  ring

theorem target_id (h : f.Valid e) (he : Admissible e) (t : Z) :
    atX (f.X e.z) (offset f t) + atX (f.X e.z) (slope f t)*e.Y +
      atX (f.X e.z) (quadratic f)*T 2 e.Y =
    sigma e.z + mu e.z*e.width^2*(e.Y-anchor f e.z t)^2 := by
  have ht : T 2 e.Y = 2*e.Y^2-1 := by
    have hh := recurrence he.band 0
    rw [zero,one he.band] at hh
    linarith only [hh]
  simp only [offset,slope,quadratic,A,at_plus,at_times,at_sq,at_rat,anchor,
    base_eq,coeff_eq,width_eq h,ht]
  push_cast
  ring
