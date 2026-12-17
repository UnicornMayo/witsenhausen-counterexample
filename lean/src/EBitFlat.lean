import EBitRect

/-! Row-major conversion and zero padding. Cropped rows stay at the
original stride so later packed operations use the same digit indices. -/
namespace AppendixE.Bit
open Finset
set_option maxHeartbeats 1700000

def retain {α : Type*} [Zero α] (m n : ℕ) (x : ℕ → α) (i : ℕ) :=
  if i%(4*m+1) < 2*m+1 ∧ i/(4*m+1) < 2*n+1 then
    x (i+m+(4*m+1)*n) else 0

theorem row_index {i j W H : ℕ} (hi : i<W) (hj : j<H) : i+W*j < W*H := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left W hj)
  rw [Nat.mul_succ,Nat.add_comm]
  exact Nat.add_lt_add_left hi _

theorem retain_index {i m n : ℕ} (hi : i%(4*m+1) < 2*m+1 ∧ i/(4*m+1) < 2*n+1) :
    i+m+(4*m+1)*n < (4*m+1)*(4*n+1) := by
  let W := 4*m+1
  have hv := row_index (show i%W+m<W by unfold W;omega)
    (show i/W+n<4*n+1 by unfold W;omega)
  rw [Nat.mul_add] at hv
  have he := Nat.mod_add_div i W
  change i+m+W*n<W*(4*n+1)
  omega

theorem pack_rows (w W H : ℕ) (x : ℕ → ℕ) :
    pack w (W*H) x = rect w W W H (fun i j => x (i+W*j)) := by
  induction H with
  | zero => simp [rect]
  | succ h ih =>
    rw [Nat.mul_succ,pack_split,ih,rect,rect,pack_snoc,←Nat.pow_mul 2 (w*W) h,
      ←Nat.mul_assoc,Nat.mul_comm _ (2^(w*W*h))]
    congr 2
    exact pack_congr fun i _ => congrArg x (Nat.add_comm _ _)

theorem pack_pad {w n k : ℕ} {x y : ℕ → ℕ} (hk : k≤n)
    (hxy : ∀ i<k, x i = y i) (hz : ∀ i, k≤i → i<n → y i = 0) :
    pack w k x = pack w n y := by
  rw [pack_congr hxy,pack,pack]
  apply sum_subset (range_mono hk)
  intro i hi hk'
  rw [hz i (Nat.le_of_not_gt (fun hl => hk' (mem_range.mpr hl))) (mem_range.mp hi),Nat.zero_mul]

theorem rect_pad {w W H b h : ℕ} {x : ℕ → ℕ → ℕ} {y : ℕ → ℕ}
    (hb : b ≤ W) (hh : h ≤ H)
    (hxy : ∀ i<W, ∀ j<H, y (i+W*j) = if i<b ∧ j<h then x i j else 0) :
    rect w W b h x = pack w (W*H) y := by
  rw [pack_rows,rect,rect]
  refine pack_pad hh ?_ ?_
  · intro j hj
    refine pack_pad hb ?_ ?_
    · intro i hi
      rw [hxy _ (hi.trans_le hb) _ (hj.trans_le hh),ite_eq_left ⟨hi,hj⟩]
    intro i hi hi'
    rw [hxy _ hi' _ (hj.trans_le hh),ite_eq_right (fun h => (Nat.not_lt_of_le hi) h.1)]
  intro j hj hj'
  unfold pack
  apply sum_eq_zero
  intro i hi
  dsimp only
  rw [hxy _ (mem_range.mp hi) _ hj',ite_eq_right (fun h => (Nat.not_lt_of_le hj) h.2),Nat.zero_mul]

theorem retain_rect (w m n : ℕ) (x : ℕ → ℕ) :
    rect w (4*m+1) (2*m+1) (2*n+1) (fun i j => x (m+i+(4*m+1)*(n+j))) =
      pack w ((4*m+1)*(4*n+1)) (retain m n x) := by
  apply rect_pad (by omega) (by omega)
  intro i hi j _
  rw [retain,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _),Nat.div_eq_of_lt hi,Nat.zero_add,
    Nat.mul_add]
  have he : i+(4*m+1)*j+m+(4*m+1)*n=m+i+((4*m+1)*n+(4*m+1)*j) := by omega
  rw [he]

theorem pack_crop {w m n : ℕ} {x : ℕ → ℕ}
    (hx : ∀ i < (4*m+1)*(4*n+1), x i < 2^w) :
    crop w m n (pack w ((4*m+1)*(4*n+1)) x) =
      pack w ((4*m+1)*(4*n+1)) (retain m n x) := by
  rw [pack_rows,rect_crop (x:=fun i j => x (i+(4*m+1)*j))
    (fun _ hi _ hj => hx _ (row_index hi hj)),retain_rect]

theorem retain_const (w m n b : ℕ) :
    pack w ((4*m+1)*(4*n+1)) (retain m n (fun _ => b)) =
      lanes (w*(4*m+1)) (2*n+1) (lanes w (2*m+1) b) := by
  rw [←retain_rect,rect,pack_const,pack_const]

#print axioms pack_crop
#print axioms retain_const
end AppendixE.Bit
