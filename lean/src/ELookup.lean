import EFitLaneNode
/-! Indexing by an estimated constant coefficient supplies only
a proof hint. The operator still checks the full residual. -/
namespace AppendixE.Lane
noncomputable section
def Format.centerKey (F : Format) (a : Model) : ℤ :=
  match a with
  | none => 0
  | some b => ((b.u / (shift F.w F.m F.n 1)+cap F.w)%radix F.w-cap F.w)

def Format.guides (F : Format) (root inv log : ℤ → Sign.Grid) (exp : ℤ → ℕ × ℕ) : Guides :=
  ⟨fun a => root (F.centerKey a),fun a => inv (F.centerKey a),fun a => log (F.centerKey a),
   fun a => exp (F.centerKey a), fun a b _ =>
      exp (F.centerKey (F.divide (F.prod (F.sub a b) (F.plus a b)) 50))⟩

def Format.choose (F : Format) (heat : ℤ → ℕ) (_ b : Model) := heat (F.centerKey b)
end
end AppendixE.Lane
