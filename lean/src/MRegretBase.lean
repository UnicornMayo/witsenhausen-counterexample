import FBridge
import VerifiedABCDE

/-! A jump interval and the fraction crossed by any proposed action. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory
structure Jump where
  x : ℝ
  l : ℝ
  r : ℝ

def Jump.size (j : Jump) := j.r - j.l
def Jump.frac (j : Jump) (x v : ℝ) :=
  if x ≤ j.x then max 0 (min 1 ((v-j.l)/j.size))
  else max 0 (min 1 ((j.r-v)/j.size))
def Jump.full (j : Jump) (x v : ℝ) := (x < j.x ∧ j.r ≤ v) ∨ (j.x < x ∧ v ≤ j.l)
def cost (a : ℝ) (e : ℝ → ℝ) (x v : ℝ) := a*(x-v)^2 + e v

def Jump.Valid (j : Jump) (a : ℝ) (e : ℝ → ℝ) : Prop :=
  j.l < j.r ∧ (∀ v, cost a e j.x j.l ≤ cost a e j.x v) ∧
    ∀ v, cost a e j.x j.r ≤ cost a e j.x v

end MainPaper.Cross
