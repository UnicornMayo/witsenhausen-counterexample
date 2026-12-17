import EBitStage

/-!
A small term elaborator for checking packed arithmetic one instruction
at a time. The reducer only proposes a Node literal. Each equation is
submitted separately to Lean.addDecl, with a proof assembled from the
congruence rules and equality reflexivity. The final comparison is
again a kernel conversion to true. No external arithmetic is used.
-/
namespace AppendixE.Stager
open Lean Meta Elab Tactic

structure Ctx where
  form : Expr
  guides : Expr
  special : Expr
  stem : Name

structure Data where
  val : Expr
  proof : Expr
  deriving Inhabited

structure State where
  memo : Std.HashMap Expr Data := {}
  steps : Nat := 0

abbrev M := StateT State MetaM

def reduce (a : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} a with
  | .ok e => return e
  | .error _ => throwError "kernel reduction failed at {a.getAppFn}"

def makeValue (v : Expr) : M Expr := do
  let x ← reduce (mkApp (mkConst ``Lane.Stage.compact) v)
  let some k := x.rawNatLit? | throwError "nonliteral packed output"
  if k = 0 then throwError "packed failure at instruction {(← get).steps}, {v.getAppFn}"
  let z := k-1
  let u := z >>> 1024
  let r : Nat := (z >>> 512) % 2^512
  let t := z % 2^512
  let packed := if u%2 = 1 then -(Int.ofNat (u/2)) else Int.ofNat (u/2)
  let ball := mkApp2 (mkConst ``Lane.Ball.mk) (mkIntLit packed) (mkIntLit (Int.ofNat r))
  let b := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Lane.Ball) ball
  let tag := if t = 0 then mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)
    else mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (mkRawNatLit (t-1))
  return mkApp2 (mkConst ``Lane.Node.mk) b tag

def stage (c : Ctx) (e op : Expr) (pre : Expr) (hs : Array Expr) : M Data := do
  let i := (← get).steps
  if i%50 = 0 || op.isAppOf ``Lane.Stage.moment then
    IO.eprintln s!"Checking instruction {i} {op.getAppFn.constName?.getD .anonymous}"
  let v ← makeValue op
  let name := Name.str c.stem s!"node{i}"
  let full := mkApp4 (mkConst ``Lane.Format.quick) c.form c.guides c.special e
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Lane.Node) full v
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Lane.Node) v
  let pf := mkApp (mkAppN (mkApp pre v) hs) refl
  addDecl (.thmDecl {name := name, levelParams := [], type := ty, value := pf})
  let result : Data := ⟨v,mkConst name⟩
  modify fun st => { memo := st.memo.insert e result, steps := st.steps+1 }
  return result

partial def walk (c : Ctx) (e : Expr) : M Data := do
  if let some hit := (← get).memo[e]? then return hit
  let v ← reduce e
  let xs := v.getAppArgs
  let pre := fun n => mkApp3 (mkConst n) c.form c.guides c.special
  if v.isAppOf ``Fit.Code.Expr.leaf then
    return ← stage c e (mkApp2 (mkConst ``Lane.Format.start) c.form xs[0]!)
      (mkApp (pre ``Lane.Stage.leaf) xs[0]!) #[]
  if v.isAppOf ``Fit.Code.Expr.single then
    let a ← walk c xs[1]!
    let op := mkApp2 (pre ``Lane.Format.unary) xs[0]! a.val
    return ← stage c e op (mkApp3 (pre ``Lane.Stage.unary) xs[0]! xs[1]! a.val) #[a.proof]
  if v.isAppOf ``Fit.Code.Expr.pair then
    let a ← walk c xs[1]!
    let b ← walk c xs[2]!
    let op := mkApp4 (pre ``Lane.Format.fastBinary) xs[0]! xs[1]! a.val b.val
    return ← stage c e op (mkApp5 (pre ``Lane.Stage.pair) xs[0]! xs[1]! xs[2]! a.val b.val)
      #[a.proof,b.proof]
  if v.isAppOf ``Fit.Code.Expr.mom then
    let a ← walk c xs[1]!
    let b ← walk c xs[2]!
    let d ← walk c xs[3]!
    let op := mkAppN (mkConst ``Lane.Stage.moment)
      #[c.form,c.guides,xs[0]!,xs[1]!,xs[2]!,a.val,b.val,d.val]
    return ← stage c e op (mkAppN (pre ``Lane.Stage.mom)
      #[xs[0]!,xs[1]!,xs[2]!,xs[3]!,a.val,b.val,d.val]) #[a.proof,b.proof,d.proof]
  throwError "Unknown expression constructor {v.getAppFn}"

def checkPage (stem : Name) (p f : Expr) : M Expr := do
  let c : Ctx := ⟨mkApp (mkConst ``Lane.Page.chart) p,mkApp (mkConst ``Lane.Page.guides) p,
    mkApp (mkConst ``Lane.Page.special) p,stem⟩
  let v := mkApp (mkConst ``Fit.Code.values) f
  let a ← walk c (mkApp (mkConst ``Fit.Code.Values.g₀) v)
  let b ← walk c (mkApp (mkConst ``Fit.Code.Values.g₁) v)
  let d ← walk c (mkApp (mkConst ``Fit.Code.price) f)
  return mkAppN (mkConst ``Lane.Stage.page)
    #[p,f,a.val,b.val,d.val,a.proof,b.proof,d.proof,reflBoolTrue]

def checkLine (stem : Name) (b i : Expr) : M Expr := do
  let f := mkApp (mkConst ``Lane.Book.f) b
  let pick := mkApp (mkConst ``Lane.Book.pick) b
  let c : Ctx := ⟨f,mkApp (mkConst ``Lane.Book.g) b,
    mkApp2 (mkConst ``Lane.Special.direct) f pick,stem⟩
  let a ← walk c (mkApp2 (mkConst ``Lane.Stage.refExpr) b i)
  return mkApp5 (mkConst ``Lane.Stage.line) b i a.val a.proof reflBoolTrue

elab "stage_lane" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (←goal.getType)
  let some (_,lhs,_) := ty.eq? | throwError "expected equality"
  let xs := lhs.getAppArgs
  let name := (← Term.getDeclName?).getD `tactic
  let proc ← if lhs.isAppOf ``Lane.Page.quick then pure checkPage
    else if lhs.isAppOf ``Lane.Book.fastVerify then pure checkLine
    else throwError "expected Page.quick or Book.fastVerify"
  let (pf,st) ← (proc name xs[0]! xs[1]!).run {}
  IO.eprintln s!"Checked {st.steps} instructions for {name}"
  goal.assign pf
  replaceMainGoal []

end AppendixE.Stager
