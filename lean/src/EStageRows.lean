import EBitStager
import EAtlasV

/-! Share every previously checked subtree across the ten components of
a reference line. Each individual instruction produces a theorem in
the same kernel environment as the final result. -/
namespace AppendixE.Lane
set_option maxHeartbeats 2500000
theorem Book.ten (b : Book)
    (h0 : b.fastVerify 0) (h1 : b.fastVerify 1) (h2 : b.fastVerify 2)
    (h3 : b.fastVerify 3) (h4 : b.fastVerify 4) (h5 : b.fastVerify 5)
    (h6 : b.fastVerify 6) (h7 : b.fastVerify 7) (h8 : b.fastVerify 8)
    (h9 : b.fastVerify 9) : b.Valid := by
  apply Book.fast_verified
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  interval_cases i <;> assumption
#print axioms Book.ten
end AppendixE.Lane

namespace AppendixE.Stager
open Lean Meta Elab Tactic

def tenRows (name : Name) (book : Expr) : M Expr := do
  let mut proof := mkApp (mkConst ``Lane.Book.ten) book
  for i in [:10] do
    let h ← checkLine name book (mkRawNatLit i)
    proof := mkApp proof h
    IO.eprintln s!"Reference {book.getAppFn} through {i} checked {(← get).steps} instructions"
  return proof

elab "stage_rows" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (←goal.getType)
  unless ty.isAppOf ``Lane.Book.Valid do throwError "Expected a reference book"
  let name := (← Term.getDeclName?).getD `tactic
  let (pf,_) ← (tenRows name ty.appArg!).run {}
  goal.assign pf
  replaceMainGoal []
end AppendixE.Stager
