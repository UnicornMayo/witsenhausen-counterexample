import EEndGlobal
import EMoment
import ESpaceResult

/-! The quantities in the consolidated comparison. All income and debit
terms use the initial state measure, with outward signs on the two sides.
No free function is used for the pair objective or for its gradient. -/
noncomputable section
namespace AppendixE.Price
open AppendixA AppendixD Set Real MeasureTheory
open End.Ref
set_option maxHeartbeats 2400000

def nominalPredictor : Predictor := ⟨k,b⟩
def eta (d : ℝ) := 0.74+0.05*(d-6.59)^2
def rate (L : ℝ) := (1+exp (-L))/800
def atomic (d L : ℝ) := d*∫ y, (d-y)*End.Heat.w d L y
def side (z d L : ℝ) : Side :=
  ⟨true, End.Heat.alpha d L-alpha z,End.Heat.beta d L,eta d⟩
def vacant (z : ℝ) : Side := ⟨false,-alpha z,0,0.5⟩

def value (s : Side) (a c u v : ℝ) :=
  a+s.eta*u^2+(s.alphaDiff-2*s.eta*u)*v^2+s.beta*(v^3-3*u*v)-
    2*c*v^4-(s.T u v)^2/(4*s.ell)

def difference (z d L x : ℝ) :=
  value (side z d L) (atomic d L) (rate L) (u z) (v z x)-w z x

def Vplus (z : ℝ) := V z (terminalCorrection (N (N (N z))))
def Vminus (z : ℝ) := H z-Vplus (-z)
def branchPotential (f : Face) (z : ℝ) := if f = .inner then Vminus z else Vplus z
def strip (z p q : ℝ) := (∫ x in right z..q, End.Ref.F z x*γ x) -
  0.085*End.D γ q (right z)+0.08*End.D γ (-p) (right (-z))
def incident (z p q d L : ℝ) := strip z p q +
  ∫ x in p..q, difference z d L x*γ x

def logMass (x : Cuts) := log ((x 1-x 0)/(x 2-x 1))

def variableCost (e : Edge) (c : Cuts) (L : ℝ) :=
  incident e.z (c 0) (c 1) e.d L + incident (-e.w) (-(c 2)) (-(c 1)) e.d (-L)

def objective (e : Edge) (f : Face) (x : Cuts) :=
  branchPotential f e.z + Vminus (-e.w) +
  variableCost e (End.quantile G ∘ x) (logMass x) - f.rate*(x 1-G (e.w-3.18))

def gradient (P : Cuts → ℝ) (a : Cuts) : Cuts :=
  fun i => deriv (fun t => P (Function.update (G ∘ a) i t)) (G (a i))

def reference (e : Edge) (witness : ℝ) (f : Face) : Cuts :=
  ![left e.z, (right e.z+left e.w)/2 - 9/4*(witness-f.rate),right e.w]
def pair (e : Edge) (witness : Face → ℝ) : Pair :=
  ⟨objective e,fun f => reference e (witness f) f,fun f => gradient (objective e f) (reference e (witness f) f)⟩

def pairPrice (e : Edge) :=
  potential e.z + potential (-e.w) + variableCost e e.actual (logMass (G ∘ e.actual))

theorem charge_eq (e : Edge) (t : Face → ℝ) :
    (pair e t).atCuts e .terminal = (pair e t).atCuts e .outer-0.014*e.changeMass := by
  simp only [Pair.atCuts,pair,objective,Face.rate,branchPotential,Edge.changeMass,
    Function.comp_apply,show e.actual 1 = e.q by rfl]
  simp

theorem at_uncharged (e : Edge) (t : Face → ℝ) (f : Face) (hf : f.rate = 0) :
    (pair e t).atCuts e f = branchPotential f e.z + Vminus (-e.w) +
      variableCost e e.actual (logMass (G ∘ e.actual)) := by
  have he : End.quantile G ∘ (G ∘ e.actual) = e.actual := by
    funext i
    exact stateLaw.inv _
  simp only [Pair.atCuts,pair,objective,hf,zero_mul,sub_zero,he]

theorem actual (e : Edge) (he : Physical e) (t : Face → ℝ) :
    (pair e t).full e = pairPrice e := by
  have hw : 0 < e.w := by linarith only [he.1.link.mean.1,he.1.lower]
  have hm : potential (-e.w) = Vminus (-e.w) := by
    simp only [potential,ite_eq_right (show ¬0 < -e.w by linarith),
      ite_eq_left (show -e.w < 0 by linarith),Vminus,Vplus]
  unfold Pair.full pairPrice
  rw [hm,at_uncharged e t .outer rfl,at_uncharged e t .inner rfl]
  have h₁ : branchPotential .outer e.z = Vplus e.z := rfl
  have h₂ : branchPotential .inner e.z = Vminus e.z := rfl
  rw [h₁,h₂]
  rcases lt_trichotomy e.z 0 with hz|hz|hz
  · rw [ite_eq_left hz]
    simp only [potential,ite_eq_left hz,ite_eq_right hz.not_gt,Vminus,Vplus]
  · rw [ite_eq_right hz.not_lt,ite_eq_right hz.not_gt,hz]
    simp only [potential,lt_self_iff_false,ite_false,Vminus,neg_zero]
    ring
  rw [ite_eq_right hz.not_gt,ite_eq_left hz]
  simp only [potential,ite_eq_left hz,Vplus]

theorem valid_pair {e : Edge} {t : Face → ℝ}
    (h : ∀ f : Face, f.Valid e → (pair e t).Check e f) : (pair e t).Tested e :=
  ⟨h,charge_eq e t⟩

#print axioms actual
end AppendixE.Price
