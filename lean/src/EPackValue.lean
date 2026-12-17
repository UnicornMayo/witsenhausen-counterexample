import EPackGrid

/-! Decode a pair of axes for a signed-frequency product. A row
stride strictly greater than the full product width avoids collisions. -/
noncomputable section
namespace AppendixE.Pack
open Sign Cheb Real
set_option maxHeartbeats 2000000
variable {B m n W i j N : ℕ} {f : ℕ → ℝ} {A U V x y : ℝ}

def Wave (m n W : ℕ) (f : ℕ → ℝ) (A U V x y : ℝ) :=
  ∀ i ≤ 2*m, ∀ j ≤ 2*n, f (idx W i j) =
    A * cos (U + ((i:ℝ)-m)*arccos x) * cos (V + ((j:ℝ)-n)*arccos y)

theorem Wave.mode_eq (hf : Wave m n W f A U V x y) (hi : i ≤ m) (hj : j ≤ n) :
    at4 m n W i j f = (4*A*cos U*cos V)*T i x*T j y := by
  have h₁ := hf (m+i) (by omega) (n+j) (by omega)
  have h₂ := hf (m-i) (by omega) (n+j) (by omega)
  have h₃ := hf (m+i) (by omega) (n-j) (by omega)
  have h₄ := hf (m-i) (by omega) (n-j) (by omega)
  rw [at4,h₁,h₂,h₃,h₄]
  simp only [Nat.cast_sub hi,Nat.cast_sub hj,Nat.cast_add,add_sub_cancel_left,
    sub_sub_cancel_left,neg_mul,cos_add,cos_neg,sin_neg,T]
  ring

theorem Wave.row_eq (hf : Wave m n W f A U V x y) (s : Z) (hi : i+s.length ≤ m+1) (hj : j≤n) :
    oneRow m n W i j s f = (4*A*cos U*cos V) * series x i s * T j y := by
  induction s generalizing i with
  | nil => simp [oneRow,series]
  | cons w s ih =>
    simp only [List.length_cons] at hi
    simp only [oneRow,hf.mode_eq (i:=i) (by omega) hj,ih (i:=i+1) (by omega),series]
    ring

theorem Wave.grid_eq (hf : Wave m n W f A U V x y) (p : Grid)
    (hi : ∀ s ∈ p, s.length ≤ m+1) (hj : j+p.length ≤ n+1) :
    grid m n W j p f = (4*A*cos U*cos V) * surface x y j p := by
  induction p generalizing j with
  | nil => simp [grid,surface]
  | cons s p ih =>
    obtain ⟨hs,hp⟩ := List.forall_mem_cons.mp hi
    simp only [List.length_cons] at hj
    simp only [grid,hf.row_eq (i:=0) (j:=j) s (by omega) (by omega),ih (j:=j+1) hp (by omega),surface]
    ring

theorem Wave.value (hf : Wave m n W f A U V x y) {p : Grid} (hp : box m n p) :
    grid m n W 0 p f = (4*A*cos U*cos V) * surface x y 0 p :=
  hf.grid_eq p hp.2 (by simpa using hp.1)

def basis (m n W : ℕ) (x y : ℝ) (k : ℕ) :=
  cos ((((k%W:ℕ):ℝ)-m)*arccos x) * cos ((((k/W:ℕ):ℝ)-n)*arccos y)

theorem decode (hw : 2*m < W) (hi : i≤2*m) (j : ℕ) :
    basis m n W x y (idx W i j) =
      cos (((i:ℝ)-m)*arccos x)*cos (((j:ℝ)-n)*arccos y) := by
  have hl := lt_of_le_of_lt hi hw
  have hv : 0<W := by omega
  rw [basis,idx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.add_mul_div_left _ _ hv,
    Nat.div_eq_of_lt hl,zero_add]

theorem output (hw : 2*m < W) {p : Grid} (hp : box m n p) (x y : ℝ) :
    grid m n W 0 p (basis m n W x y) = 4*surface x y 0 p := by
  have hh : Wave m n W (basis m n W x y) 1 0 0 x y := by
    intro i hi j _
    simp only [decode hw hi,zero_add,one_mul]
  simpa using hh.value hp

theorem product_value (hw : 4*m < W) {p q : Grid} (hp : box m n p) (hq : box m n q)
    (x y : ℝ) :
    grid m n W 0 p (fun k => grid m n W 0 q (fun l => basis (2*m) (2*n) W x y (k+l))) =
      16*surface x y 0 p*surface x y 0 q := by
  have hh : Wave m n W (fun k => grid m n W 0 q
      (fun l => basis (2*m) (2*n) W x y (k+l))) (4*surface x y 0 q) 0 0 x y := by
    intro i hi j hj
    have h' : Wave m n W (fun l => basis (2*m) (2*n) W x y (idx W i j+l)) 1
        (((i:ℝ)-m)*arccos x) (((j:ℝ)-n)*arccos y) x y := by
      intro u hu v _
      have he : idx W i j + idx W u v = idx W (i+u) (j+v) := by unfold idx;ring
      simp only [he, decode (m:=2*m) (W:=W) (i:=i+u) (by omega) (by omega),one_mul]
      push_cast
      ring_nf
    simp only [h'.value hq,zero_add]
    ring
  rw [hh.value hp]
  rw [cos_zero]
  ring

#print axioms product_value
end AppendixE.Pack
