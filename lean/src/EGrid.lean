import ESign

/-! Bivariate integer certificate. On a cell in X, clear the denominators
of every row, then certify every resulting column in Y. A separate
rational split of the Y interval is allowed for each column. -/
noncomputable section
namespace AppendixE.Sign
open Cheb Set
set_option maxHeartbeats 1800000

variable {x y w : ℝ} {a b d : ℤ}

theorem sweep_eq (hx : x ∈ Set.Icc (-1) 1) (he : (a:ℝ)+b*y=x*w)
    (hd : (d:ℝ)+d*y=w) (c s p q : Z) (i : ℕ) (r : ℝ)
    (hs : read y s = r*w^i) (hp : read y p = T i x*w^i)
    (hq : read y q = T (i+1) x*w^(i+1)) :
    read y (sweep a b d c s p q) = (r + series x i c)*w^(i+c.length) := by
  induction c generalizing s p q i r with
  | nil => simpa only [series,sweep,add_zero,List.length_nil] using hs
  | cons u c ih =>
    rw [series,← add_assoc,sweep,List.length_cons,show i+(c.length+1)=i+1+c.length by omega]
    refine ih _ _ _ _ _ ?_ hq ?_
    · rw [read_lin,read_add,read_scale,hp,hs,hd]
      ring
    rw [read_add,read_lin,read_scale,read_lin,read_lin,hq,hp,hd]
    push_cast
    linear_combination 2*T (i+1) x*w^(i+1)*he - w^(i+2)*recurrence hx i

theorem clear_eq (hx : x ∈ Set.Icc (-1) 1) (he : (a:ℝ)+b*y=x*w)
    (hd : (d:ℝ)+d*y=w) (c : Z) :
    read y (clear a b d c) = series x 0 c * w^c.length := by
  simpa only [Nat.zero_add,zero_add,clear] using sweep_eq hx he hd c [] [1] [a,b] 0 0
    (by simp [read]) (by simp [read]) (by simp [read,one hx];linarith only [he])

abbrev Grid := List Z

def surface (x y : ℝ) (i : ℕ) : Grid → ℝ
  | [] => 0
  | c::t => series x 0 c*T i y + surface x y (i+1) t

def mix (u y : ℝ) (i : ℕ) : Grid → ℝ
  | [] => 0
  | c::t => read u c*T i y + mix u y (i+1) t

def col (p : Grid) := p.map (fun r => r.headD 0)
def drop (p : Grid) := p.map List.tail
def lift (a b d : ℤ) (p : Grid) := p.map (clear a b d)

theorem split (p : Grid) (u y : ℝ) (i : ℕ) :
    mix u y i p = series y i (col p) + u*mix u y i (drop p) := by
  induction p generalizing i with
  | nil => simp [mix,series,drop,col]
  | cons c t ih =>
    have h : read u c = ↑(c.headD 0)+u*read u c.tail := by
      cases c <;> simp [read]
    rw [mix,h,ih]
    simp only [drop,col,List.map_cons,series,mix]
    ring

theorem lift_eq {u : ℝ} (hx : x ∈ Set.Icc (-1) 1) (he : (a:ℝ)+b*u=x*w)
    (hd : (d:ℝ)+d*u=w) (p : Grid) (i n : ℕ) (hn : ∀ c ∈ p, c.length = n) :
    mix u y i (lift a b d p) = surface x y i p * w^n := by
  induction p generalizing i with
  | nil => simp [lift,mix,surface]
  | cons c t ih =>
    obtain ⟨hc,ht⟩ := List.forall_mem_cons.mp hn
    change mix u y i (clear a b d c::lift a b d t) = _
    rw [mix,surface,clear_eq hx he hd,hc,ih _ ht]
    ring

def D : ℤ := 4194304
def both (m : ℤ) (c : Z) := test (clear (-D) m D c) && test (clear m (D+1) D c)

theorem halves {c : Z} {m : ℤ} (hy : y ∈ Icc (-1) 1) (h : both m c = true) :
    0 < series y 0 c := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
  rcases lt_or_ge ((D:ℝ)*y) (m:ℝ) with ha|ha
  · exact cell hy (by decide) (by unfold D;push_cast;linarith [hy.1]) ha hl
  exact cell hy (by decide) ha (by unfold D;push_cast;linarith [hy.2]) hr

def pass : Z → Grid → Bool
  | [], p => p.all List.isEmpty
  | m::t, p => both m (col p) && pass t (drop p)

theorem end_zero (p : Grid) (y u : ℝ) (i : ℕ) (h : p.all List.isEmpty = true) :
    mix u y i p = 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons c t ih =>
    simp only [List.all_cons,Bool.and_eq_true,List.isEmpty_iff] at h
    rw [h.1,mix,read,zero_mul,zero_add,ih _ h.2]

theorem pass_bound {u : ℝ} (hu : 0 ≤ u) (hy : y ∈ Icc (-1) 1) (p : Grid) (ms : Z)
    (hm : pass ms p = true) : 0 ≤ mix u y 0 p := by
  induction ms generalizing p with
  | nil => exact (end_zero p y u 0 hm).ge
  | cons m t ih =>
    rw [pass,Bool.and_eq_true] at hm
    rw [split]
    exact add_nonneg (halves hy hm.1).le (mul_nonneg hu (ih _ hm.2))

theorem grid_cell {p : Grid} {n : ℕ} {ms : Z}
    (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1)
    (hd : 0 < d) (hl : (a:ℝ) ≤ d*x) (hu : (d:ℝ)*x < b)
    (hn : p.all (fun r => decide (r.length = n)) = true)
    (hm : pass ms (lift a b d p) = true) (hne : ms ≠ []) :
    0 < surface x y 0 p := by
  let u := (d*x-a)/(b-d*x)
  have hv : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hu).le
  have hw : 0 < (d:ℝ)+d*u := add_pos_of_pos_of_nonneg (by exact_mod_cast hd)
    (mul_nonneg (by exact_mod_cast hd.le) hv)
  have he : (a:ℝ)+b*u=x*(d+d*u) := by
    have hh : u*(b-d*x)=d*x-a := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    linarith only [hh]
  simp only [List.all_eq_true,decide_eq_true_eq] at hn
  apply pos_of_mul_pos_left _ (pow_pos hw n).le
  rw [← lift_eq hx he rfl p 0 n hn]
  cases ms with
  | nil => contradiction
  | cons m t =>
    rw [pass,Bool.and_eq_true] at hm
    rw [split]
    exact add_pos_of_pos_of_nonneg (halves hy hm.1) (mul_nonneg hv (pass_bound hv hy _ _ hm.2))

#print axioms grid_cell
end AppendixE.Sign
