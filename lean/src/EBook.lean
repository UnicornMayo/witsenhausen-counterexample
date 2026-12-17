import EFitLaneComplete
import ELookup

/-! The ten components that enter a univariate reference evaluation.
Only the three undifferentiated terms from each of the two incoming
overlap functions are needed. -/
namespace AppendixE.Lane
open Fit.Code
noncomputable section
set_option maxHeartbeats 2600000

def index : Field → ℕ
  | .h => 0 | .k => 1 | .u => 2
  | .out .a => 3 | .out .alpha => 4 | .out .beta => 5
  | .back .a => 6 | .back .alpha => 7 | .back .beta => 8
  | .potential => 9
  | _ => 20

structure Book where
  f : Format
  g : Guides
  pick : Model → Model → ℕ
  field : ℕ → Field
  line : ℕ → Line

def Book.entry (B : Book) (i : ℕ) : Entry := ⟨B.field i,B.line i,B.f,B.g,B.pick⟩
def Book.entries (B : Book) := (List.range 10).map B.entry
def Book.Valid (B : Book) := ∀ e ∈ B.entries, e.Valid 92
def Book.verify (B : Book) (i : ℕ) :=
  let t := B.line i
  let a := B.line 0
  decide (B.f.k = 92 ∧ 0<t.width ∧ t.width=a.width ∧ t.center=a.center) &&
    B.f.near (B.f.run B.g (Special.direct B.f B.pick) (reference (a.arg B.f) (B.field i)))
      [t.p] t.error

theorem Book.valid_at {B : Book} {i : ℕ} (h : B.verify i) : (B.entry i).Valid 92 := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  change (B.line i).Valid 92 (B.field i)
  rw [←h.1.1]
  apply Line.checked (F:=B.f) (g:=B.g) (pick:=B.pick) h.1.2.1
  have ha : (B.line i).arg B.f = (B.line 0).arg B.f := by
    rw [Line.arg,Line.arg,h.1.2.2.1,h.1.2.2.2]
  rw [Line.check,ha]
  exact h.2

theorem Book.verified {B : Book} (h : (List.range 10).all B.verify) : B.Valid := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact valid_at (List.all_eq_true.mp h i hi)

def page (f : Format) (g : Guides) (pick : Model → Model → ℕ)
    (sep : ℤ) (a b : Book) : Page :=
  ⟨f,g,pick,a.entries++b.entries,fun i v => if f.centerKey v ≤ sep then index i else 10+index i⟩

theorem page_valid {f : Format} {g : Guides} {pick : Model → Model → ℕ} {sep : ℤ}
    {a b : Book} (hf : f.k=92) (ha : a.Valid) (hb : b.Valid) : (page f g pick sep a b).valid := by
  intro e he
  change e.Valid f.k
  rw [hf]
  exact (List.mem_append.mp he).elim (ha e) (hb e)

#print axioms Book.verified
#print axioms page_valid
end
end AppendixE.Lane
