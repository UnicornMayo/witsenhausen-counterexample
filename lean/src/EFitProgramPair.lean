import EFitProgramIncidence

/-! Exact assembly of both oriented charges, the gradient in mass
coordinates and the two signed debit denominators. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set End.Ref
set_option maxHeartbeats 4000000
set_option maxRecDepth 9950

def mkedge (z d : ℝ) : Edge := ⟨0,0,0,z,z+d⟩
def switches (z d q : ℝ) : Cuts := ![left z,z+q,right (z+d)]
def rate : Face → Expr
  | .terminal => 0.014
  | _ => 0
def eta (d : Expr) := 0.74+0.05*(d-6.59)^2
def logOdds (z d q : Expr) :=
  lg (mass z q 0)-lg (mass (-(z+d)) (d-q) 0)+d*(z+d/2)/25

structure Values where
  cost : Expr
  g₀ : Expr
  g₁ : Expr
  g₂ : Expr

def Values.real (x y : ℝ) (v : Values) : Compare.Values :=
  ⟨eval x y v.cost,![eval x y v.g₀,eval x y v.g₁,eval x y v.g₂]⟩
def combine (z d q : Expr) (f : Face) (a b : Charge) : Values :=
  let w := z+d
  let mid := z+d/2
  let l := ratio z mid
  let r := ratio w mid
  let t := a.flow*l-b.flow*r
  let c₁ := t/(mass z q 0*l)
  let c₂ := t/(mass (-w) (d-q) 0*r)
  ⟨l*a.price+r*b.price,a.gp-c₁,a.gq-b.gq+c₁+c₂-rate f,-b.gp-c₂⟩
def evaluate (z d q : Expr) (f : Face) :=
  let L := logOdds z d q
  let a := incidence z q (inputs d L 1) (eta d) (Compare.flag f)
  let b := incidence (-(z+d)) (d-q) (inputs d L (-1)) (eta d) true
  combine z d q f a b

theorem outer (w : ℝ) : left (-w)= -right w := by
  rw [left,right,neg_neg];ring
theorem inner (z d q : ℝ) : -(z+d)+(d-q)= -(z+q) := by ring

variable (x y : ℝ) (z d q : Expr) (a b : Charge) (f : Face)
@[simp] theorem Charge.price_real : eval x y a.price=(a.real x y).price := rfl
@[simp] theorem Charge.gp_real : eval x y a.gp=(a.real x y).gp := rfl
@[simp] theorem Charge.gq_real : eval x y a.gq=(a.real x y).gq := rfl
@[simp] theorem Charge.flow_real : eval x y a.flow=(a.real x y).flow := rfl
@[simp] theorem eta_eval : eval x y (eta d) = Price.eta (eval x y d) := by simp [eta,Price.eta]
@[simp] theorem rate_eval : eval x y (rate f) = f.rate := by cases f <;> simp [rate,Face.rate]
@[simp] theorem logOdds_eval :
    eval x y (logOdds z d q)=Compare.logOdds (mkedge (eval x y z) (eval x y d))
      (switches (eval x y z) (eval x y d) (eval x y q)) := by
  simp [logOdds,Compare.logOdds,mkedge,Edge.d,Edge.mid,switches,Compare.M₁,Compare.M₂,outer,inner,-neg_add_rev]

@[simp] theorem combine_eval :
    (combine z d q f a b).real x y =
      Compare.combine (mkedge (eval x y z) (eval x y d)) f
        (switches (eval x y z) (eval x y d) (eval x y q)) (a.real x y) (b.real x y) := by
  simp [Values.real,combine,Compare.combine,mkedge,Edge.d,Edge.mid,switches,
    Compare.M₁,Compare.M₂,outer,inner,-neg_add_rev]

@[simp] theorem evaluate_eval :
    (evaluate z d q f).real x y =
      Compare.evaluate (mkedge (eval x y z) (eval x y d)) f
        (switches (eval x y z) (eval x y d) (eval x y q)) := by
  simp [evaluate,Compare.evaluate,mkedge,Edge.d,switches,outer,inner,-neg_add_rev]

@[simp] theorem Values.cost_real (v : Values) : eval x y v.cost = (v.real x y).cost := rfl
@[simp] theorem Values.g₀_real (v : Values) : eval x y v.g₀ = (v.real x y).g 0 := rfl
@[simp] theorem Values.g₁_real (v : Values) : eval x y v.g₁ = (v.real x y).g 1 := rfl
@[simp] theorem Values.g₂_real (v : Values) : eval x y v.g₂ = (v.real x y).g 2 := rfl

#print axioms evaluate_eval
end AppendixE.Fit.Code
