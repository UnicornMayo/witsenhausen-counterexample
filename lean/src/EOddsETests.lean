import EOddsKernel

/-! The remaining scaled first-derivative tests, one per orientation and row. -/
namespace AppendixE.Odds.Arc
open Intv

def ECheck (e : Edge) (c : Cuts) (d₀ : ℝ) (p r : Params) : Prop :=
  Hit p.E (leftSide e c d₀).e ∧ Hit p.J (leftSide e c d₀).g ∧
  Hit r.E (rightSide e c d₀).e ∧ Hit r.J (rightSide e c d₀).g

structure ETests : Prop where
  one : ∀ {e : Edge} {c : Cuts}, Physical e → e.Box c → R₁ e c → ECheck e c 5.8 l1 r1
  two : ∀ {e : Edge} {c : Cuts}, Physical e → e.Box c → R₂ e c → ECheck e c 5.8 l2 r2
  three : ∀ {e : Edge} {c : Cuts}, Physical e → e.Box c → R₃ e c → ECheck e c 6.1 l3 r3
  four : ∀ {e : Edge} {c : Cuts}, Physical e → e.Box c → R₄ e c → ECheck e c 6.4 l4 r4
  five : ∀ {e : Edge} {c : Cuts}, Physical e → e.Box c → R₅ e c → ECheck e c 6.4 l5 r5
  six : ∀ {e : Edge} {c : Cuts}, Physical e → e.Box c → R₆ e c → ECheck e c 6.75 l6 r6

end AppendixE.Odds.Arc
