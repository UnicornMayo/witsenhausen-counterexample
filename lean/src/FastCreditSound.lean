import FastCredit

/-! Exactness of the natural-number overlap evaluator at every spacing
covered by the Gaussian sample table. -/
namespace SampleNat

private theorem append_credit (s t : Grid.Samples) (x y : Int) :
    Grid.credit (s ++ t) x y = Grid.credit s x y + Grid.credit t x y := by
  induction s with
  | nil => simp [Grid.credit]
  | cons p s ih =>
    rcases p with ⟨u,v⟩
    simp only [List.cons_append, Grid.credit, ih, Int.add_assoc]

private def sample (base l r q : Nat) : Int × Int :=
  (Grid.readAt Packed.data (base+q) l, Grid.readAt Packed.data (base+64-q) r)

private theorem accum_eq (base l r x y z : Nat) :
    (accum base l r x y z : Int) =
    Grid.credit ((List.range z).map (sample base l r)) x y := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [List.range_succ, List.map_append, append_credit, accum]
    change ((accum base l r x y z + term base l r x y z:Nat):Int) = _
    rw [Int.natCast_add, ih]
    simp only [List.map_cons, List.map_nil, sample, Grid.credit, Packed.read, Int.add_zero]
    change _ + (((x*Packed.get (base+z) l)*(y*Packed.get (base+64-z) r) /
      (x*Packed.get (base+z) l+y*Packed.get (base+64-z) r) : Nat) : Int) = _
    rw [Int.natCast_ediv, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]

private theorem rates_eq (a b : Grid.V) (hk : 72 ≤ Grid.sep a b) (hk' : Grid.sep a b < 160) :
    Grid.rates (Grid.make Packed.data) a b =
    Grid.mesh Packed.data (Grid.sep a b) (channel a.2.val + 2*channel b.2.val) := by
  have hi : Grid.rateIndex a b < 352 := by
    unfold Grid.rateIndex
    split <;> split <;> omega
  have hj : 72+Grid.rateIndex a b/4 = Grid.sep a b := by
    unfold Grid.rateIndex
    split <;> split <;> omega
  have hn : Grid.rateIndex a b%4 = channel a.2.val + 2*channel b.2.val := by
    unfold Grid.rateIndex channel
    split <;> split <;> omega
  simp [Grid.rates, Grid.make, hi, hj, hn]

set_option maxRecDepth 4096 in
private theorem sum65_eq (base l r x y : Nat) :
    sum65 (term base l r x y) = accum base l r x y 65 := by rfl

theorem credit_eq (a b : Grid.V) (x y : Nat) (hk : 72 ≤ Grid.sep a b) (hk' : Grid.sep a b < 160) :
    (credit (Grid.sep a b) a.2.val b.2.val x y : Int) =
    Grid.credit (Grid.rates (Grid.make Packed.data) a b).samples x y := by
  rw [rates_eq a b hk hk', credit_def, sum65_eq, accum_eq]
  have hl : (channel a.2.val + 2*channel b.2.val)%2 = channel a.2.val := by
    unfold channel
    split <;> split <;> omega
  have hr : (channel a.2.val + 2*channel b.2.val)/2 = channel b.2.val := by
    unfold channel
    split <;> split <;> omega
  simp only [Grid.mesh, hl, hr, Grid.table]
  rfl

#print axioms credit_eq
end SampleNat
