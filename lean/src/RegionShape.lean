import Leaf
import Single

/-! The high-price formula is forced when the largest gap and the two
smallest radii still satisfy its test. Every gap below 156 passes for
all labels. Channel membership is constant on each label interval. -/
namespace Forest

def shape (B : Box) (P : Plane) : Bool :=
  Nat.ble 72 B.x && Nat.blt B.y 160 &&
  Nat.blt B.u 38 && Nat.blt B.v 38 &&
  Nat.blt 0 P.h && Nat.ble P.h 27 &&
  (Nat.blt B.u 25 || Nat.ble 25 B.l) &&
  (Nat.blt B.v 25 || Nat.ble 25 B.r) &&
  (Nat.ble B.y 155 || Nat.blt 0 P.low ||
    decide (18*((B.y:Int)+1) ≤ Grid.radius B.u + Grid.radius B.v + 200))

private theorem radius_steps :
    (List.range 37).all (fun n => decide (Grid.radius (n+1) ≤ Grid.radius n)) = true := by
  decide +kernel

theorem radius_anti {a b : Nat} (h : a ≤ b) (hb : b < 38) : Grid.radius b ≤ Grid.radius a := by
  induction h with
  | refl => exact le_rfl
  | step h ih =>
    rename_i b
    have hh := List.all_eq_true.mp radius_steps b (List.mem_range.mpr (by omega))
    exact le_trans (of_decide_eq_true hh) (ih (by omega))

theorem shape_ok {B : Box} {P : Plane} {i k n m : Nat}
    (h : shape B P = true) (hmem : Has B i k n m) :
    72 ≤ k ∧ k < 160 ∧ n < 38 ∧ m < 38 ∧ 0 < P.h ∧ P.h ≤ 27 ∧
    SampleNat.channel n = SampleNat.channel B.l ∧
    SampleNat.channel m = SampleNat.channel B.r ∧
    (P.low = 0 → 18*((k:Int)+1) ≤ Grid.radius n + Grid.radius m + 200) := by
  simp only [shape,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hn⟩,hm⟩,hp⟩,hq⟩,hl⟩,hr⟩,hg⟩ := h
  obtain ⟨_,_,hk,hk',hn₁,hn₂,hm₁,hm₂⟩ := hmem
  refine ⟨le_trans hx hk, lt_of_le_of_lt hk' hy, lt_of_le_of_lt hn₂ hn, lt_of_le_of_lt hm₂ hm,
    hp,hq,?_,?_,?_⟩
  · unfold SampleNat.channel
    split <;> split <;> omega
  · unfold SampleNat.channel
    split <;> split <;> omega
  · intro hz
    have ha := radius_anti hn₂ hn
    have hb := radius_anti hm₂ hm
    have hu := radius_anti (a:=B.u) (b:=37) (by omega) (by decide)
    have hv := radius_anti (a:=B.v) (b:=37) (by omega) (by decide)
    have hm : Grid.radius 37 = 1304 := by decide
    omega

#print axioms shape_ok
end Forest
