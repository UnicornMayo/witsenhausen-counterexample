import EBitStager
import EFitLaneMemo

/-! Staged output checking, including preverified moment tables.
The table lookups use the exact same Page.memo interpreter as the
monolithic Boolean test. -/
noncomputable section
namespace AppendixE.Lane.Stage
open Fit.Code
set_option maxHeartbeats 3100000

variable (p : Page) (cells : List Memo)

theorem read (e : Expr) (u : Node) (h : p.memo cells e = u) :
    p.memo cells e = u := h

theorem single (f : Single) (e : Expr) (a u : Node)
    (h : p.memo cells e = a) (k : p.chart.unary p.guides p.cached f a = u) :
    p.memo cells (.single f e) = u := by rw [Page.memo,h,k]

def binary (f : PairOp) (e d : Expr) (a b : Node) :=
  watch p.chart cells (.pair f e d) (p.chart.fastBinary p.guides p.cached f e a b)

theorem pairMemo (f : PairOp) (e d : Expr) (a b u : Node)
    (h : p.memo cells e = a) (j : p.memo cells d = b)
    (k : binary p cells f e d a b = u) :
    p.memo cells (.pair f e d) = u := by rw [Page.memo,h,j];exact k

theorem output (f : Face) (a b c : Node)
    (h : p.memo cells (values f).g₀ = a)
    (k : p.memo cells (values f).g₁ = b)
    (l : p.memo cells (price f) = c)
    (r : Report.check ⟨a.ball,b.ball,c.ball⟩ p.chart f = true) :
    p.memoCheck cells f = true := by
  unfold Page.memoCheck Page.memoReport
  rw [h,k,l]
  exact r

#print axioms output
end AppendixE.Lane.Stage
end

namespace AppendixE.Stager
open Lean Meta Elab Tactic

structure ChartCtx where
  page : Expr
  cells : Expr
  stem : Name

def save (c : ChartCtx) (e op pre : Expr) (hs : Array Expr) : M Data := do
  let i := (← get).steps
  if i%50 = 0 then IO.eprintln s!"Checking instruction {i}"
  let v ← makeValue op
  let name := Name.str c.stem s!"node{i}"
  let full := mkApp3 (mkConst ``Lane.Page.memo) c.page c.cells e
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Lane.Node) full v
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Lane.Node) v
  let pf := mkApp (mkAppN (mkApp pre v) hs) refl
  addDecl (.thmDecl {name := name, levelParams := [], type := ty, value := pf})
  let result : Data := ⟨v,mkConst name⟩
  modify fun st => { memo := st.memo.insert e result, steps := st.steps+1 }
  return result

def isCell (v : Expr) : M Bool := do
  if v.isAppOf ``Fit.Code.Expr.mom then return true
  if !v.isAppOf ``Fit.Code.Expr.pair then return false
  let xs := v.getAppArgs
  if !(← reduce xs[0]!).isConstOf ``Fit.Code.PairOp.sub then return false
  if !(← reduce xs[1]!).isAppOf ``Fit.Code.Expr.mom then return false
  return (← reduce xs[2]!).isAppOf ``Fit.Code.Expr.mom

partial def chart (c : ChartCtx) (e : Expr) : M Data := do
  if let some hit := (← get).memo[e]? then return hit
  let v ← reduce e
  let xs := v.getAppArgs
  let pre := fun n => mkApp2 (mkConst n) c.page c.cells
  if v.isAppOf ``Fit.Code.Expr.leaf || (← isCell v) then
    return ← save c e (mkApp (pre ``Lane.Page.memo) e) (mkApp (pre ``Lane.Stage.read) e) #[]
  if v.isAppOf ``Fit.Code.Expr.single then
    let a ← chart c xs[1]!
    let op := mkApp5 (mkConst ``Lane.Format.unary)
      (mkApp (mkConst ``Lane.Page.chart) c.page)
      (mkApp (mkConst ``Lane.Page.guides) c.page)
      (mkApp (mkConst ``Lane.Page.cached) c.page) xs[0]! a.val
    return ← save c e op (mkApp3 (pre ``Lane.Stage.single) xs[0]! xs[1]! a.val) #[a.proof]
  if v.isAppOf ``Fit.Code.Expr.pair then
    let a ← chart c xs[1]!
    let b ← chart c xs[2]!
    let op := mkApp5 (pre ``Lane.Stage.binary) xs[0]! xs[1]! xs[2]! a.val b.val
    return ← save c e op (mkApp5 (pre ``Lane.Stage.pairMemo) xs[0]! xs[1]! xs[2]! a.val b.val)
      #[a.proof,b.proof]
  throwError "Unknown expression constructor {v.getAppFn}"

def checkOutput (c : ChartCtx) (f : Expr) : M Expr := do
  let v := mkApp (mkConst ``Fit.Code.values) f
  let a ← chart c (mkApp (mkConst ``Fit.Code.Values.g₀) v)
  let b ← chart c (mkApp (mkConst ``Fit.Code.Values.g₁) v)
  let d ← chart c (mkApp (mkConst ``Fit.Code.price) f)
  return mkAppN (mkConst ``Lane.Stage.output)
    #[c.page,c.cells,f,a.val,b.val,d.val,a.proof,b.proof,d.proof,reflBoolTrue]

elab "stage_output " p:term:max cells:term:max f:term:max : tactic => withMainContext do
  let goal ← getMainGoal
  let page ← instantiateMVars (← Term.elabTermEnsuringType p (mkConst ``Lane.Page))
  let ds ← instantiateMVars (← Term.elabTermEnsuringType cells
      (mkApp (mkConst ``List [0]) (mkConst ``Lane.Memo)))
  let face ← instantiateMVars (← Term.elabTermEnsuringType f (mkConst ``Face))
  let name := (← Term.getDeclName?).getD `tactic
  let (pf,st) ← (checkOutput ⟨page,ds,name⟩ face).run {}
  IO.eprintln s!"Checked {st.steps} instructions for {name}"
  goal.assign pf
  replaceMainGoal []

end AppendixE.Stager
