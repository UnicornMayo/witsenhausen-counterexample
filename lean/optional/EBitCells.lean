import EBitStager
import EFitLaneMemo

/-! A staged proof of each certified moment table. The table test
uses exactly the same interpreter as Memo.check, with an independently
checked equation for each intermediate node. -/
noncomputable section
namespace AppendixE.Lane.Stage
open Chart

def tables (p : Page) (xs : List Memo) := xs.all (fun c => c.check p)

theorem nil (p : Page) : tables p [] = true := rfl

theorem cons (p : Page) (m : Memo) (xs : List Memo) (a : Node)
    (h : p.chart.quick p.guides (Special.direct p.chart p.pick) m.key = a)
    (k : m.table.test p.chart a.ball = true)
    (t : tables p xs = true) : tables p (m::xs) = true := by
  have hm : m.check p = true := by
    unfold Memo.check Format.fast
    rw [h];exact k
  exact Bool.and_eq_true_iff.mpr ⟨hm,t⟩

#print axioms cons
end AppendixE.Lane.Stage
end

namespace AppendixE.Stager
open Lean Meta Elab Tactic

partial def checkCells (c : Ctx) (p ds : Expr) : M Expr := do
  let v ← reduce ds
  if v.isAppOf ``List.nil then return mkApp (mkConst ``Lane.Stage.nil) p
  unless v.isAppOf ``List.cons do throwError "expected list of table entries"
  let xs := v.getAppArgs
  let m := xs[1]!
  let a ← walk c (mkApp (mkConst ``Lane.Memo.key) m)
  let b ← checkCells c p xs[2]!
  return mkAppN (mkConst ``Lane.Stage.cons)
    #[p,m,xs[2]!,a.val,a.proof,reflBoolTrue,b]

elab "stage_cells " p:term : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (←goal.getType)
  let some (_,lhs,_) := ty.eq? | throwError "expected equality"
  let page ← instantiateMVars (← Term.elabTermEnsuringType p (mkConst ``Lane.Page))
  let name := (← Term.getDeclName?).getD `tactic
  let form := mkApp (mkConst ``Lane.Page.chart) page
  let pick := mkApp (mkConst ``Lane.Page.pick) page
  let c : Ctx := ⟨form,mkApp (mkConst ``Lane.Page.guides) page,
    mkApp2 (mkConst ``Lane.Special.direct) form pick,name⟩
  let (pf,st) ← (checkCells c page lhs.appArg!).run {}
  IO.eprintln s!"Checked {st.steps} instructions for {name}"
  goal.assign pf
  replaceMainGoal []

end AppendixE.Stager
