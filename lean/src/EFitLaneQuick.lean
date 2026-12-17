import EFitLaneFast
import EFitLaneComplete

/-! The common-origin moment operation is selected by comparing
the actual arguments as expressions. Equality of rounded models
alone would be insufficient to justify this simplification. -/
noncomputable section
namespace AppendixE.Fit.Code
deriving instance DecidableEq for Expr
end AppendixE.Fit.Code
namespace AppendixE.Lane
open Fit.Code
set_option maxHeartbeats 3500000
set_option maxRecDepth 10500

def Format.quick (F : Format) (g : Guides) (h : Special) : Expr → Node
  | .leaf c => F.start c
  | .single f a => F.unary g h f (F.quick g h a)
  | .pair f a b => F.fastBinary g h f a (F.quick g h a) (F.quick g h b)
  | .mom j z w d =>
    if z=w then node (F.core (F.quick g h z).ball (F.quick g h d).ball j)
    else F.momentNode g j (F.quick g h z) (F.quick g h w) (F.quick g h d)

def Format.fast (F : Format) (g : Guides) (h : Special) (e : Expr) :=
  (F.quick g h e).ball

def Line.quick (L : Line) (F : Format) (g : Guides) (pick : Model → Model → ℕ) (i : Field) :=
  F.near (F.fast g (Special.direct F pick) (reference (L.arg F) i)) [L.p] L.error

variable {F : Format} {s : Special} {g : Guides} {pick : Model → Model → ℕ}
  {x y : ℝ} {L : Line} {i : Field}

theorem Format.quick_valid (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    (h : s.Safe F x y) (g : Guides) (e : Expr) :
    F.Accept x y (F.quick g s e) (eval x y e) := by
  induction e with
  | leaf c => exact Format.Accept.start hx hy c
  | single f a ih => exact F.unary_valid g h f _ _ ih
  | pair f a b ha hb => exact F.fastBinary_valid h ha hb g f
  | mom i z w d hz hw hd =>
    rw [Format.quick,eval]
    split
    next he =>
      subst w
      exact (hz.1.core hd.1 i).packNode
    exact (hz.1.moment hw.1 hd.1 i _ _).packNode

theorem Format.fast_valid (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    (h : s.Safe F x y) (g : Guides) (e : Expr) :
    F.Valid x y (F.fast g s e) (eval x y e) :=
  (F.quick_valid hx hy h g e).1

theorem Line.quick_checked (hw : 0 < L.width) (h : L.quick F g pick i) :
    L.Valid F.k i := by
  intro u hu
  have hh := F.fast_valid hu (by exact ⟨by norm_num,by norm_num⟩ : (0:ℝ) ∈ Fit.Ball.unit)
    (Special.direct_safe F pick _ _) g (reference (L.arg F) i)
  rw [reference_real,Line.arg_eval hw] at hh
  simpa only [Format.D,Int.cast_pow,Int.cast_ofNat,Sign.surface,Cheb.zero,mul_one,add_zero] using
    hh.near (q:=[L.p]) (r:=L.error) h

def Format.quickReport (F : Format) (g : Guides) (s : Special) (f : Face) : Report :=
  ⟨F.fast g s (values f).g₀,F.fast g s (values f).g₁,F.fast g s (price f)⟩

theorem Format.quickReport_valid (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit)
    (hs : s.Safe F x y) (g : Guides) (f : Face) :
    (F.quickReport g s f).Valid F f x y := by
  have h₀ := F.fast_valid hx hy hs g (values f).g₀
  have h₁ := F.fast_valid hx hy hs g (values f).g₁
  have h₂ := F.fast_valid hx hy hs g (price f)
  rw [Values.g₀_real,values_real] at h₀
  rw [Values.g₁_real,values_real] at h₁
  rw [price_real] at h₂
  exact ⟨h₀,h₁,h₂⟩

def Entry.quick (e : Entry) (k : ℕ) :=
  decide (e.format.k=k ∧ 0 < e.line.width) &&
  e.line.quick e.format e.guides e.pick e.i

theorem Entry.quick_checked {e : Entry} {k : ℕ} (h : e.quick k) : e.Valid k := by
  simp only [Entry.quick,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [Entry.Valid,←h.1.1]
  exact Line.quick_checked h.1.2 h.2

def Page.quick (p : Page) (f : Face) :=
  (p.chart.quickReport p.guides p.special f).check p.chart f
def Page.quickTables (p : Page) := p.table.all (fun e => e.quick p.chart.k)
theorem Page.valid_of_quick {p : Page} (hp : p.quickTables) : p.valid :=
  fun _ he => Entry.quick_checked (List.all_eq_true.mp hp _ he)

theorem Page.quick_fits {p : Page} (hp : p.valid) {f : Face} (hc : p.quick f)
    (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    Fit.Compare.Fits tolerance f x y :=
  Report.fits (p.chart.quickReport_valid hx hy (p.safe hp x y) p.guides f) hc

theorem quick_valid {P : Face → Page} (h : ∀ f, (P f).valid)
    (hc : ∀ f, (P f).quick f) : GaussianComparison :=
  fun f _ hx _ hy => Page.quick_fits (h f) (hc f) hx hy

#print axioms Line.quick_checked
#print axioms quick_valid
end AppendixE.Lane
