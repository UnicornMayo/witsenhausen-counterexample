import EPack

/-! Reflect both Chebyshev indices into signed frequencies and shift
them into a rectangle. All packed values are integers. -/
noncomputable section
namespace AppendixE.Pack
open Sign
set_option maxHeartbeats 1800000

def idx (W i j : ℕ) := i+W*j

def box (m n : ℕ) (p : Grid) :=
  p.length ≤ n+1 ∧ ∀ r ∈ p, r.length ≤ m+1

instance (m n : ℕ) (p : Grid) : Decidable (box m n p) := by unfold box; infer_instance

def at4 (m n W i j : ℕ) (f : ℕ → ℝ) :=
    (f (idx W (m+i) (n+j)) + f (idx W (m-i) (n+j))) +
    (f (idx W (m+i) (n-j)) + f (idx W (m-i) (n-j)))

def mode (B m n W i j : ℕ) (w : ℤ) :=
    (w*(B:ℤ)^(idx W (m+i) (n+j)) + w*(B:ℤ)^(idx W (m-i) (n+j))) +
    (w*(B:ℤ)^(idx W (m+i) (n-j)) + w*(B:ℤ)^(idx W (m-i) (n-j)))

def row (B m n W i j : ℕ) : Z → ℤ
  | [] => 0
  | w::s => mode B m n W i j w + row B m n W (i+1) j s

def code (B m n W j : ℕ) : Grid → ℤ
  | [] => 0
  | s::p => row B m n W 0 j s + code B m n W (j+1) p

def rowWt : Z → ℤ
  | [] => 0
  | w::s => (|w|+|w|)+(|w|+|w|)+rowWt s

def wt : Grid → ℤ
  | [] => 0
  | s::p => rowWt s + wt p

def oneRow (m n W i j : ℕ) : Z → Eval
  | [] => fun _ => 0
  | w::s => fun f => w*at4 m n W i j f + oneRow m n W (i+1) j s f

def grid (m n W j : ℕ) : Grid → Eval
  | [] => fun _ => 0
  | s::p => fun f => oneRow m n W 0 j s f + grid m n W (j+1) p f

variable {B m n W i j N : ℕ}

theorem rep_mode (w : ℤ) (hi : i≤m) (hj : j≤n) (hn : idx W (2*m) (2*n) < N) :
    Rep B N (mode B m n W i j w) ((|w|+|w|)+(|w|+|w|)) (fun f => w*at4 m n W i j f) := by
  have hl (a b : ℕ) (h : a ≤ 2*m) (k : b ≤ 2*n) := Rep.atom (B:=B) w
    (show idx W a b < N from lt_of_le_of_lt (Nat.add_le_add h (Nat.mul_le_mul_left W k)) hn)
  simpa only [mode,at4,mul_add] using
    ((hl (m+i) (n+j) (by omega) (by omega)).add (hl (m-i) (n+j) (by omega) (by omega))).add
      ((hl (m+i) (n-j) (by omega) (by omega)).add (hl (m-i) (n-j) (by omega) (by omega)))

theorem rep_row (s : Z) (hi : i+s.length ≤ m+1) (hj : j≤n) (hn : idx W (2*m) (2*n) < N) :
    Rep B N (row B m n W i j s) (rowWt s) (oneRow m n W i j s) := by
  induction s generalizing i with
  | nil => exact Rep.zero
  | cons w s ih =>
    simp only [List.length_cons] at hi
    exact (rep_mode w (show i≤m by omega) hj hn).add (ih (i:=i+1) (by omega))

theorem rep_grid (p : Grid) (hi : ∀ s ∈ p, s.length ≤ m+1)
    (hj : j+p.length ≤ n+1) (hn : idx W (2*m) (2*n) < N) :
    Rep B N (code B m n W j p) (wt p) (grid m n W j p) := by
  induction p generalizing j with
  | nil => exact Rep.zero
  | cons s p ih =>
    obtain ⟨hs,hp⟩ := List.forall_mem_cons.mp hi
    simp only [List.length_cons] at hj
    exact (rep_row s (show 0+s.length ≤ m+1 by omega) (show j≤n by omega) hn).add
      (ih (j:=j+1) hp (by omega))

theorem Rep.scale {u r : ℤ} {a : Eval} (h : Rep B N u r a) (w : ℤ) :
    Rep B N (w*u) (|w| * r) (fun f => w*a f) := by
  induction h with
  | zero => simpa using (Rep.zero (B:=B) (n:=N))
  | atom z hi => simpa only [Int.cast_mul,abs_mul,mul_assoc] using Rep.atom (B:=B) (w*z) hi
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik

#print axioms rep_grid
end AppendixE.Pack
