import EFitEvaluation

/-! A reduction of Price.FitTables to three scalar comparisons on each
face. Only shifted Gaussian moments and six heat moments enter those
expressions. Every integer grid is the same grid used by Price. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real Set Price End.Ref
set_option maxHeartbeats 3400000
set_option maxRecDepth 8700

def debit (mid x g k : ℝ) := ratio x mid*g^2/(2*(k-x*g/75))
def score (e : Edge) (f : Face) (a : Cuts) :=
  let v := evaluate e f a
  v.cost + f.rate * window e.mid (a 1) (e.w-3.18) 0 -
    debit e.mid (a 0) (v.g 0) 0.015 - ratio (e.w+2.16) e.mid*(v.g 2)^2/0.03 -
    debit e.mid (a 1) (v.g 1) 0.04

theorem density_eq (e : Edge) : e.density=γ e.mid := rfl

theorem score_eq {e : Edge} {a : Cuts} (he : Physical e) (ha : e.Box a) (f : Face) :
    score e f a =
      (objective e f (G ∘ a)-e.bill a (Price.gradient (objective e f) a))/e.density := by
  have h : End.quantile G ∘ (G ∘ a) = a := funext fun _ => stateLaw.inv _
  have hl : logMass (G ∘ a)=Odds.logRatio a := rfl
  rw [score,evaluate_eq he ha,objective,h,hl,density_eq]
  simp only [Function.comp_apply,window_zero,debit,ratio_eq,Edge.bill,charge]
  ring

def cuts (e : Edge) (f : Face) : Cuts :=
  let gap := e.d-R e.z-R (-e.w)
  let q := R e.z+gap/2-2.25*(witness e f-f.rate)
  ![e.z-R (-e.z),e.z+q,e.w+R e.w]

theorem cuts_eq (e : Edge) (f : Face) : cuts e f = reference e (witness e f) f := by
  funext i
  fin_cases i <;> simp [cuts,reference,left,right,Edge.d];ring

def Scalars (e : Edge) (f : Face) :=
  let a := cuts e f
  let g := (evaluate e f a).g
  (column0 f).covers (f.X e.z) e.Y (a 0*g 0) ∧
  (column1 f).covers (f.X e.z) e.Y (a 1*g 1) ∧
  Exact.enclosed f e (score e f a)

def Tables := ∀ e : Edge, Physical e → ∀ f : Face, f.Valid e → Scalars e f

theorem tables_iff : Tables ↔ FitTables := by
  unfold Tables FitTables
  refine forall_congr' fun e => forall_congr' fun he =>
    forall_congr' fun f => forall_congr' fun hf => ?_
  have ha := witness_valid he.1 hf
  simp only [Scalars,cuts_eq,exact_gradient he ha,score_eq he ha]

theorem enclosure (h : Tables) : Enclosures witness := Price.enclosure (tables_iff.mp h)

#print axioms score_eq
#print axioms tables_iff
#print axioms enclosure
end AppendixE.Fit.Compare
