import EFitLaneApply
import EFitLaneCheck

/-! Final reduction of the Gaussian comparison to Boolean tests.
The only input is integer hint data, selectors and their checked
outcomes. Empty, unmatched and invalid fields do not certify a
chart. No assumption about the accuracy of an initial guess is used. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Code
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000

structure Entry where
  i : Field
  line : Line
  format : Format
  guides : Guides
  pick : Model → Model → ℕ

def Entry.check (e : Entry) (k : ℕ) :=
  decide (e.format.k=k ∧ 0 < e.line.width) &&
  e.line.check e.format e.guides e.pick e.i

def Entry.Valid (e : Entry) (k : ℕ) := e.line.Valid k e.i

theorem Entry.checked {e : Entry} {k : ℕ} (h : e.check k) : e.Valid k := by
  simp only [Entry.check,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [Entry.Valid,←h.1.1]
  exact Line.checked h.1.2 h.2

structure Page where
  chart : Format
  guides : Guides
  pick : Model → Model → ℕ
  table : List Entry
  select : Field → Model → ℕ

def Page.access (p : Page) (i : Field) (a : Model) :=
  match p.table[p.select i a]? with
  | none => none
  | some e => if e.i=i then p.chart.substitute a e.line else none

def Page.special (p : Page) : Special :=
  ⟨p.access,fun i a b => p.chart.heatAt (p.pick a b) i a b⟩
def Page.tables (p : Page) := p.table.all (fun e => e.check p.chart.k)
def Page.valid (p : Page) := ∀ e ∈ p.table, e.Valid p.chart.k

variable {p : Page} {x y : ℝ}
theorem Page.valid_of_check (h : p.tables) : p.valid :=
  fun _ he => Entry.checked (List.all_eq_true.mp h _ he)

theorem Page.safe (hp : p.valid) (x y : ℝ) : p.special.Safe p.chart x y := by
  constructor
  · intro i a z hz
    change p.chart.Valid x y (p.access i a) (i.get z)
    unfold Page.access
    split
    · exact Format.Valid.fail
    next e he =>
      split
      next hi =>
        rw [←hi]
        exact hz.substitute (hp e (List.mem_of_getElem? he))
      exact Format.Valid.fail
  intro i a b d hd l hl
  exact hd.heatAt hl _ _

def Page.test (p : Page) (f : Face) :=
  (p.chart.report p.guides p.special f).check p.chart f

theorem Page.fits (hp : p.valid) {f : Face} (hc : p.test f)
    (hx : x ∈ Fit.Ball.unit) (hy : y ∈ Fit.Ball.unit) :
    Fit.Compare.Fits tolerance f x y :=
  Report.fits (p.chart.report_valid hx hy (p.safe hp x y) p.guides f) hc

def complete (P : Face → Page) :=
  [Face.inner,.outer,.terminal].all fun f => (P f).tables && (P f).test f

theorem complete_valid {P : Face → Page} (h : complete P) : GaussianComparison := by
  intro f x hx y hy
  have hw := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h f (by cases f <;> simp))
  exact Page.fits (Page.valid_of_check hw.1) hw.2 hx hy

theorem complete_pair {P : Face → Page} (h : complete P) : Price.PairTest :=
  pair_test (complete_valid h)

#print axioms complete_valid
#print axioms complete_pair
end AppendixE.Lane
