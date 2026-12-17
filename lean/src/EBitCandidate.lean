import EBitFloor
import EBitCrop
import EPacket

/-! Floor rounding followed by spectral truncation, allowing guard
digits above the rectangular product. High signed coefficients are
removed in biased representation before cropping. -/
namespace AppendixE.Bit
open Finset
set_option maxHeartbeats 2200000

variable {w m n k N L : ℕ} {x : ℕ → ℤ}

/-- Remove the high guard digits without allowing a signed borrow. -/
def clip (w N L : ℕ) (u : ℤ) : ℤ :=
  ↑(biasCode w N u % 2^((w+1)*L)) - (lanes (w+1) L (2^w):ℤ)

theorem clip_eq (hx : mass N x < (2^w:ℤ)) (hl : L ≤ N) :
    clip w N L (spack (w+1) N x) = spack (w+1) L x := by
  have h : ∀ i<N, |x i| < (2^w:ℤ) := fun i hi => (mass_entry hi).trans_lt hx
  have hu := biased_lt (w:=w) (x:=x) (n:=N) fun i hi => (abs_lt.mp (h i hi)).2
  have hb : ∀ i<L, -((2^w:ℕ):ℤ) ≤ x i := by
    intro i hi
    push_cast
    exact (abs_lt.mp (h _ (hi.trans_le hl))).1.le
  rw [clip,biased_eq (fun i hi => (abs_lt.mp (h i hi)).1.le),pack_mod hu hl,
    pack_biased _ hb,pack_const,add_sub_cancel_left]

theorem mass_mono (x : ℕ → ℤ) (hl : L ≤ N) : mass L x ≤ mass N x :=
  sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => abs_nonneg _)

theorem mass_retain (m n : ℕ) (x : ℕ → ℤ) :
    mass ((4*m+1)*(4*n+1)) (retain m n x) ≤ mass ((4*m+1)*(4*n+1)) x := by
  let L := (4*m+1)*(4*n+1)
  let S := (range L).filter (fun i => i%(4*m+1)<2*m+1 ∧ i/(4*m+1)<2*n+1)
  let f i := i+m+(4*m+1)*n
  have hi : Set.InjOn f S := by
    intro i _ j _ he
    unfold f at he
    omega
  have hs : S.image f ⊆ range L := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (retain_index (mem_filter.mp hj).2)
  have he : mass L (retain m n x) = ∑ i ∈ S.image f, |x i| := by
    rw [sum_image hi]
    unfold mass S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    unfold retain
    split_ifs <;> simp [f]
  exact he.le.trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _)

theorem retain_support (m n : ℕ) (x : ℕ → ℤ) (i : ℕ) (hi : retain m n x i ≠ 0) :
    i%(4*m+1) ≤ 2*m ∧ i/(4*m+1) ≤ 2*n := by
  unfold retain at hi
  split_ifs at hi with h
  · omega
  exact False.elim (hi rfl)

def candidate (w m n k : ℕ) (u : ℤ) : ℤ :=
  let L := (4*m+1)*(4*n+1)
  scrop (w+1) m n (2^w) (clip w (L+L) L (floorCode w (L+L) k u))

theorem candidate_eq (hx : mass N x < (2^w:ℤ)) (hk : k≤w)
    (hN : N = (4*m+1)*(4*n+1)+(4*m+1)*(4*n+1)) :
    candidate w m n k (spack (w+1) N x) =
      spack (w+1) ((4*m+1)*(4*n+1)) (retain m n (fun i => x i / (2^k:ℤ))) := by
  subst N
  have h := (mass_floor _ k x).trans_lt hx
  let L := (4*m+1)*(4*n+1)
  have hl : L ≤ L+L := Nat.le_add_right _ _
  have hu := (mass_mono _ hl).trans_lt h
  simp only [candidate]
  rw [floorCode_eq hx hk,clip_eq h hl]
  exact spack_crop_abs (fun i hi => (mass_entry hi).trans_lt hu)

theorem exists_candidate {u M : ℤ} {a : Pack.Eval}
    (h : Pack.Rep (2^(w+1)) ((4*m+1)*(4*n+1)+(4*m+1)*(4*n+1)) u M a)
    (hm : M+↑((4*m+1)*(4*n+1)+(4*m+1)*(4*n+1)) < (2^w:ℤ)) (hk : k≤w) :
    ∃ t : ℕ → ℤ, spack (w+1) ((4*m+1)*(4*n+1)) t = candidate w m n k u ∧
      mass ((4*m+1)*(4*n+1)) t ≤ M+↑((4*m+1)*(4*n+1)+(4*m+1)*(4*n+1)) ∧
      ∀ i<(4*m+1)*(4*n+1), t i ≠ 0 → i%(4*m+1)≤2*m ∧ i/(4*m+1)≤2*n := by
  obtain ⟨x,hx,hp,_⟩ := h.digits
  let L := (4*m+1)*(4*n+1)
  have hl : L ≤ L+L := Nat.le_add_right _ _
  have h₁ : M ≤ M+↑(L+L) := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have h₂ := hp.trans_lt (h₁.trans_lt hm)
  let y i := x i/(2^k:ℤ)
  refine ⟨retain m n y,?_,?_,fun i _ => retain_support m n y i⟩
  · rw [←hx]
    exact (candidate_eq h₂ hk rfl).symm
  exact (mass_retain m n y).trans ((mass_mono y hl).trans
    ((mass_floor _ k x).trans (hp.trans h₁)))

#print axioms clip_eq
#print axioms mass_retain
#print axioms candidate_eq
#print axioms exists_candidate
end AppendixE.Bit
