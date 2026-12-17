import ELane
import EBitFlat

/-! Embed a real Chebyshev grid into the packed complex representation.
Each nonzero frequency is paired with its reflection on both axes.
The factor four is retained for zero frequencies as well. -/
noncomputable section
namespace AppendixE.Lane
open Bit Pack Sign Cheb Finset
set_option maxHeartbeats 2000000

variable {m n i j : ℕ} {p : Grid} {x y : ℝ}

theorem idx_decode (hi : i ≤ 2*m) (j : ℕ) :
    (idx (W m) i j) % W m = i ∧ (idx (W m) i j) / W m = j := by
  have hl : i < W m := by unfold W;omega
  unfold idx
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _),Nat.div_eq_of_lt hl,zero_add]
  exact ⟨rfl,rfl⟩

theorem support_of_grid {t : ℕ → ℤ} (hp : box m n p)
    (hf : ∀ f, lin (L m n) t f = grid m n (W m) 0 p f) :
    Support m n t := by
  intro i hi hne
  by_contra h
  let f (k : ℕ) : ℝ := if k=i then 1 else 0
  have hw : Wave m n (W m) f 0 0 0 0 0 := by
    intro a ha b hb
    have hx : idx (W m) a b ≠ i := by
      intro he
      apply h
      rw [←he,(idx_decode ha b).1,(idx_decode ha b).2]
      exact ⟨ha,hb⟩
    simp [f,hx]
  have hs := (hf f).trans (hw.value hp)
  simp [Pack.lin,f,mul_ite,hi] at hs
  exact hne hs

def corners (m n i j : ℕ) : Eval := at4 m n (W m) i j

theorem corners_val (hi : i≤m) (hj : j≤n) (x y : ℝ) :
    Cval (corners m n i j) (phase (W m) m n x y) = ↑(4*T i x*T j y:ℝ) := by
  have d (a b : ℕ) (h : a≤2*m) : phase (W m) m n x y (idx (W m) a b) =
      Complex.exp (((((a:ℝ)-m)*Real.arccos x+((b:ℝ)-n)*Real.arccos y:ℝ):ℂ)*Complex.I) := by
    rw [phase,(idx_decode h b).1,(idx_decode h b).2]
  have h₁ := d (m+i) (n+j) (by omega)
  have h₂ := d (m-i) (n+j) (by omega)
  have h₃ := d (m+i) (n-j) (by omega)
  have h₄ := d (m-i) (n-j) (by omega)
  apply Complex.ext <;>
    simp only [Cval,corners,at4,h₁,h₂,h₃,h₄,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,Nat.cast_sub hi,Nat.cast_sub hj,
      Nat.cast_add,add_sub_cancel_left,sub_sub_cancel_left,neg_mul,Real.cos_add,
      Real.sin_add,Real.cos_neg,Real.sin_neg,T] <;> ring

theorem row_val (s : Z) (hi : i+s.length≤m+1) (hj : j≤n) (x y : ℝ) :
    Cval (oneRow m n (W m) i j s) (phase (W m) m n x y) =
      ↑(4*series x i s*T j y:ℝ) := by
  induction s generalizing i with
  | nil => simp [Cval,oneRow,series];rfl
  | cons z s ih =>
    simp only [List.length_cons] at hi
    rw [oneRow,Cval.add,Cval.scale]
    change (z:ℂ)*Cval (corners m n i j) _ + _ = _
    rw [corners_val (by omega : i≤m) hj,ih (i:=i+1) (by omega),series]
    push_cast
    ring

theorem grid_val (p : Grid) (hi : ∀ s ∈ p, s.length≤m+1) (hj : j+p.length≤n+1) (x y : ℝ) :
    Cval (grid m n (W m) j p) (phase (W m) m n x y) =
      ↑(4*surface x y j p:ℝ) := by
  induction p generalizing j with
  | nil => simp [Cval,grid,surface];rfl
  | cons s p ih =>
    obtain ⟨hs,hp⟩ := List.forall_mem_cons.mp hi
    simp only [List.length_cons] at hj
    rw [grid,Cval.add,row_val s (by omega) (by omega),ih (j:=j+1) hp (by omega),surface]
    push_cast
    ring

theorem embed (w : ℕ) (hp : box m n p) :
    ∃ t : ℕ → ℤ, Support m n t ∧
      spack (w+1) (L m n) t = code (2^(w+1)) m n (W m) 0 p ∧
      mass (L m n) t ≤ wt p ∧ ∀ x y, val m n x y t = 4*(surface x y 0 p:ℂ) := by
  have hh := rep_grid (B:=2^(w+1)) (N:=L m n) (W:=W m) (m:=m) (n:=n) (j:=0) p hp.2
    (by simpa using hp.1)
    (row_index (show 2*m<W m by unfold W;omega) (show 2*n<4*n+1 by omega))
  obtain ⟨t,hc,hm,hf⟩ := hh.digits
  refine ⟨t,support_of_grid hp hf,hc,hm,fun x y => ?_⟩
  rw [val,show lin (L m n) t=grid m n (W m) 0 p from funext hf,
    grid_val p hp.2 (by simpa using hp.1)]
  push_cast
  rfl

#print axioms support_of_grid
#print axioms grid_val
#print axioms embed
end AppendixE.Lane
