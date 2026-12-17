import EFitProgramOps

/-! Heat inputs and the oriented nominal predictor. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set
set_option maxHeartbeats 4200000
set_option maxRecDepth 9800

structure Input where
  a : Expr
  α : Expr
  β : Expr
  da : Expr
  db : Expr
  c : Expr
  dc : Expr

def Input.real (x y : ℝ) (v : Input) : Heat.Input :=
  ⟨eval x y v.a,eval x y v.α,eval x y v.β,eval x y v.da,eval x y v.db,eval x y v.c,eval x y v.dc⟩

def coeff (d L σ : Expr) (i : ℕ) :=
  sum (fun j => nat (i.choose j)*heat d L j*σ^j/2^(i-j)) (i+1)

def inputs (d L σ : Expr) : Input :=
  let q := coeff d L σ
  let w := ex (-(σ*L)/2-d^2/8)
  let val := fun i : ℕ => w*d^i/nat i.factorial*(d^2*(q i-q (i+1))-2*nat i*q (i-1))
  let slope := fun i : ℕ => w*d^i/nat i.factorial*(-d^2*(q (i+1)-q (i+2))+2*nat i*q i)
  let t := ex (-(σ*L))
  ⟨val 0,val 2,val 3,slope 2,slope 3,(1+t)/800,-t/800⟩

def inward (z : Expr) := inputs (z- -succ (-z)) (odds (-succ (-z)) z) (-1)
def outward (z : Expr) := inputs (succ z-z) (odds z (succ z)) 1

structure Meta where
  h : Expr
  k : Expr
  u : Expr
  out : Input
  back : Input

def Meta.real (x y : ℝ) (m : Meta) : Compare.Meta :=
  ⟨eval x y m.h,eval x y m.k,eval x y m.u,m.out.real x y,m.back.real x y⟩
def Meta.flip (m : Meta) : Meta := ⟨-m.h,m.k,m.u,m.back,m.out⟩

def raw (z : Expr) : Meta :=
  let m := full z
  let h := m 1/m 0
  let f := outward z
  let a := inward z
  let k := 0.04/(1.04+f.α+a.α)
  ⟨h,k,(m 2/m 0-h^2)*k^2,f,a⟩

variable (x y : ℝ) (d L σ : Expr)
@[simp] theorem coeff_eval (i : ℕ) :
    eval x y (coeff d L σ i)=Heat.coeff (eval x y d) (eval x y L) (eval x y σ) i := by
  simp [coeff,Heat.coeff]
@[simp] theorem inputs_eval :
    (inputs d L σ).real x y=Heat.inputs (eval x y d) (eval x y L) (eval x y σ) := by
  simp [Input.real,inputs,Heat.inputs,Heat.U]
@[simp] theorem inward_eval : (inward d).real x y=Compare.inward (eval x y d) := by
  simp [inward,Compare.inward]
@[simp] theorem outward_eval : (outward d).real x y=Compare.outward (eval x y d) := by
  simp [outward,Compare.outward]
@[simp] theorem Input.alpha (a : Input) : eval x y a.α=(a.real x y).α := rfl
@[simp] theorem Input.beta (a : Input) : eval x y a.β=(a.real x y).β := rfl
@[simp] theorem Input.atom (a : Input) : eval x y a.a=(a.real x y).a := rfl
@[simp] theorem Input.derivA (a : Input) : eval x y a.da=(a.real x y).α' := rfl
@[simp] theorem Input.derivB (a : Input) : eval x y a.db=(a.real x y).β' := rfl
@[simp] theorem Input.coord (a : Input) : eval x y a.c=(a.real x y).c := rfl
@[simp] theorem Input.rate (a : Input) : eval x y a.dc=(a.real x y).c' := rfl
@[simp] theorem raw_eval : (raw d).real x y=Compare.raw (eval x y d) := by
  unfold raw Compare.raw
  rw [Meta.real]
  simp
@[simp] theorem flip_eval (m : Meta) : m.flip.real x y=(m.real x y).flip := by
  simp [Meta.flip,Compare.Meta.flip,Meta.real]

#print axioms inputs_eval
#print axioms raw_eval
end AppendixE.Fit.Code
