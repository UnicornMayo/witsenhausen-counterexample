import EChebyshev

/-! Exact sign certificates for Chebyshev expansions. For an interval
[a/d,b/d) and a nonnegative parameter y substitute
x=(a+by)/(d+dy). Clear one positive denominator at every recurrence.
Only integer arithmetic is required to exhibit the resulting coefficients. -/
noncomputable section
namespace AppendixE.Sign
open Set Cheb
set_option maxHeartbeats 1800000
abbrev Z := List ℤ

def read (y : ℝ) : Z → ℝ
  | [] => 0
  | a::t => a+y*read y t
def series (x : ℝ) (i : ℕ) : Z → ℝ
  | [] => 0
  | a::t => a*T i x + series x (i+1) t

def add : Z → Z → Z
  | [], t => t
  | s, [] => s
  | a::s, b::t => (a+b)::add s t

def scale (a : ℤ) (s : Z) := s.map (fun i => a*i)
def lin (a b : ℤ) (s : Z) := add (scale a s) (0::scale b s)

theorem read_add (y : ℝ) (s t : Z) : read y (add s t) = read y s + read y t := by
  induction s generalizing t with
  | nil => simp [add,read]
  | cons a s ih =>
    cases t with
    | nil => simp [add,read]
    | cons b t => rw [add,read,read,read,ih,Int.cast_add];ring

theorem read_scale (y : ℝ) (a : ℤ) (s : Z) : read y (scale a s) = a*read y s := by
  induction s with
  | nil => simp [scale,read]
  | cons b t ih =>
    change read y ((a*b)::scale a t) = _
    rw [read,read,ih,Int.cast_mul]
    ring

theorem read_lin (y : ℝ) (a b : ℤ) (s : Z) :
    read y (lin a b s) = (a+b*y)*read y s := by
  rw [lin,read_add,read,read_scale,read_scale,Int.cast_zero]
  ring

def sweep (a b d : ℤ) : Z → Z → Z → Z → Z
  | [], s, _, _ => s
  | c::t, s, p, q =>
    sweep a b d t (lin d d (add s (scale c p))) q
      (add (lin (2*a) (2*b) q) (scale (-1) (lin d d (lin d d p))))

def clear (a b d : ℤ) (c : Z) := sweep a b d c [] [1] [a,b]

variable {x y w : ℝ} {a b d : ℤ}
theorem sweep_pos (hx : x ∈ Set.Icc (-1) 1) (hw : 0 < w) (he : (a:ℝ)+b*y=x*w)
    (hd : (d:ℝ)+d*y=w) (c s p q : Z) (i : ℕ) (r : ℝ)
    (hs : read y s = r*w^i) (hp : read y p = T i x*w^i)
    (hq : read y q = T (i+1) x*w^(i+1)) (ht : 0 < read y (sweep a b d c s p q)) :
    0 < r + series x i c := by
  induction c generalizing s p q i r with
  | nil =>
    rw [series,add_zero]
    exact pos_of_mul_pos_left (hs ▸ (show 0 < read y s from ht)) (pow_pos hw _).le
  | cons u c ih =>
    rw [series,← add_assoc]
    rw [sweep] at ht
    refine ih _ _ _ _ _ ?_ hq ?_ ht
    · rw [read_lin,read_add,read_scale,hp,hs,hd]
      ring
    rw [read_add,read_lin,read_scale,read_lin,read_lin,hq,hp,hd]
    push_cast
    linear_combination 2*T (i+1) x*w^(i+1)*he - w^(i+2)*recurrence hx i

def test : Z → Bool
  | [] => false
  | c::t => decide (0 < c) && t.all (fun x => decide (0 ≤ x))

theorem read_pos {s : Z} (hy : 0 ≤ y) (h : test s = true) : 0 < read y s := by
  have hn (t : Z) (ht : ∀ x ∈ t, 0 ≤ x) : 0 ≤ read y t := by
    induction t with
    | nil => exact le_rfl
    | cons a t ih =>
      obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp ht
      rw [read]
      exact add_nonneg (by exact_mod_cast ha) (mul_nonneg hy (ih hb))
  cases s with
  | nil => contradiction
  | cons c t =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast h.1) (mul_nonneg hy (hn t h.2))

theorem cell {c : Z} (hx : x ∈ Set.Icc (-1) 1) (hd : 0 < d)
    (hl : (a:ℝ) ≤ d*x) (hu : (d:ℝ)*x < b) (hc : test (clear a b d c) = true) :
    0 < series x 0 c := by
  let y := (d*x-a)/(b-d*x)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hu).le
  have hw : 0 < (d:ℝ)+d*y := add_pos_of_pos_of_nonneg (by exact_mod_cast hd)
    (mul_nonneg (by exact_mod_cast hd.le) hy)
  have he : (a:ℝ)+b*y=x*(d+d*y) := by
    have hm : y*(b-d*x)=d*x-a := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    linarith only [hm]
  have ht := sweep_pos hx hw he rfl c [] [1] [a,b] 0 0
    (by simp [read]) (by simp [read]) (by simp [read,one hx];linarith only [he]) (read_pos hy hc)
  simpa using ht

#print axioms cell
end AppendixE.Sign
