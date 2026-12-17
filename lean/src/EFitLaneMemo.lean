import EFitLanePanel

/-! Reusing preverified subexpressions. The trigger compares the
literal scalar syntax. Its correctness never depends on a heuristic
comparison of two approximate numbers. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Code Chart
set_option maxHeartbeats 4000000
set_option maxRecDepth 15500

structure Memo where
  key : Expr
  table : Tube

def Memo.Valid (c : Memo) (F : Format) (x y : ℝ) :=
  c.table.In F x y (eval x y c.key)

def Memo.check (c : Memo) (p : Page) :=
  c.table.test p.chart (p.chart.fast p.guides (Special.direct p.chart p.pick) c.key)

def matchesKey (a b : Expr) := decide (a=b)
def readCell (F : Format) (cells : List Memo) (e : Expr) (d : Node) :=
  match cells.find? (fun c => matchesKey c.key e) with
  | none => d
  | some c => node (c.table.model F)

def watch (F : Format) (cells : List Memo) (e : Expr) (d : Node) :=
  match e with
  | .pair .sub (.mom ..) (.mom ..) => readCell F cells e d
  | .mom .. => readCell F cells e d
  | _ => d

def Page.memo (p : Page) (cells : List Memo) : Expr → Node
  | .leaf c => p.chart.start c
  | .single f a => p.chart.unary p.guides p.cached f (p.memo cells a)
  | .pair f a b => watch p.chart cells (.pair f a b)
      (p.chart.fastBinary p.guides p.cached f a (p.memo cells a) (p.memo cells b))
  | .mom j z w d => watch p.chart cells (.mom j z w d)
      (if z=w then node (p.chart.core (p.memo cells z).ball (p.memo cells d).ball j)
       else p.chart.momentNode p.guides j (p.memo cells z) (p.memo cells w) (p.memo cells d))

def Page.memoReport (p : Page) (cells : List Memo) (f : Face) : Report :=
  ⟨(p.memo cells (values f).g₀).ball,(p.memo cells (values f).g₁).ball,
    (p.memo cells (price f)).ball⟩

def Page.memoCheck (p : Page) (cells : List Memo) (f : Face) :=
  (p.memoReport cells f).check p.chart f

variable {F : Format} {p : Page} {x y : ℝ} {c : Memo} {cells : List Memo}
  {a : Node} {e : Expr} {f : Face}

theorem Memo.checked (h : c.check p) (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    c.Valid p.chart x y :=
  Tube.checked (p.chart.fast_valid hx hy (Special.direct_safe p.chart p.pick x y)
    p.guides c.key) h

theorem readCell_valid (hc : ∀ c ∈ cells, c.Valid F x y) (ha : F.Accept x y a (eval x y e)) :
    F.Accept x y (readCell F cells e a) (eval x y e) := by
  unfold readCell
  split
  · exact ha
  next c h =>
    have hm := List.mem_of_find?_eq_some h
    have hh := List.find?_some h
    have he : c.key=e := of_decide_eq_true hh
    rw [←he]
    exact (Tube.In.valid (hc c hm)).packNode

theorem watch_valid (hc : ∀ c ∈ cells, c.Valid F x y) (ha : F.Accept x y a (eval x y e)) :
    F.Accept x y (watch F cells e a) (eval x y e) := by
  unfold watch
  split <;> first | exact ha | exact readCell_valid hc ha

theorem Page.memo_valid (hp : p.valid) (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    (hc : ∀ c ∈ cells, c.Valid p.chart x y) (e : Expr) :
    p.chart.Accept x y (p.memo cells e) (eval x y e) := by
  have hs := p.cached_safe hp x y
  induction e with
  | leaf c => exact Format.Accept.start hx hy c
  | single f a ih => exact p.chart.unary_valid p.guides hs _ _ _ ih
  | pair f a b ha hb =>
    rw [Page.memo]
    exact watch_valid hc (p.chart.fastBinary_valid hs ha hb p.guides f)
  | mom i z w d hz hw hd =>
    rw [Page.memo]
    apply watch_valid hc
    rw [eval]
    split
    next he =>
      subst w
      exact (hz.1.core hd.1 i).packNode
    exact (hz.1.moment hw.1 hd.1 i _ _).packNode

theorem Page.memo_fits (hp : p.valid) (h : p.memoCheck cells f)
    (hc : ∀ c ∈ cells, c.check p)
    (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    Fit.Compare.Fits tolerance f x y := by
  have ht : ∀ c ∈ cells, c.Valid p.chart x y := fun c he => Memo.checked (hc c he) hx hy
  have h₀ := (p.memo_valid hp hx hy ht (values f).g₀).1
  have h₁ := (p.memo_valid hp hx hy ht (values f).g₁).1
  have h₂ := (p.memo_valid hp hx hy ht (price f)).1
  rw [Values.g₀_real,values_real] at h₀
  rw [Values.g₁_real,values_real] at h₁
  rw [price_real] at h₂
  exact Report.fits (r:=p.memoReport cells f) (F:=p.chart) ⟨h₀,h₁,h₂⟩ h

#print axioms Page.memo_fits
end AppendixE.Lane
