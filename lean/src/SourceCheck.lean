import IntegerGrid

/-! A finite row check on the already constructed source arms. The
soundness theorem is in SourceShape.lean. -/
namespace Grid

@[inline] def samplePrice (p : Row) (u : Nat) : Int := p[u]?.getD high

@[inline] def priceOK (p : Row) (u : Nat) : Bool :=
  let v := samplePrice p u
  decide (-20000000 ≤ v ∧ v ≤ high ∧
          (u ≤ 15 → v ≤ 640000000) ∧
          (269 ≤ u → 640000000 ≤ v) ∧
          (280 ≤ u → low ≤ v) ∧
          (15 ≤ u → u < 320 → v ≤ samplePrice p (u+1)) ∧
          (u = 320 → v = high))

def rowOK (p : Row) : Bool := (List.range 321).all (priceOK p)
def sourceOK (d : Data) : Bool :=
  positions.all fun i => labels.all fun n => rowOK (d.atV (i,n)).price

end Grid
