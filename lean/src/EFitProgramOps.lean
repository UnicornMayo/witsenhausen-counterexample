import EFitProgram
import EFitClosed

/-! The assignments shared by the unary and bivariate charts. -/
noncomputable section
namespace AppendixE.Fit.Code
open Real Set
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

def nat (n : ℕ) := Expr.leaf (.nat n)
def sci (n : ℕ) (s : Bool) (k : ℕ) := Expr.leaf (.sci n s k)
def X := Expr.leaf .X
def Y := Expr.leaf .Y
def witness (f : Face) := Expr.leaf (.slope f)
def root := Expr.single .root
def ex := Expr.single .exp
def lg := Expr.single .log
def lift (c : Field) := Expr.single (.lift c)
def heat (d L : Expr) (i : ℕ) := Expr.pair (.heat i) d L
def mom (z w d : Expr) (i : ℕ) := Expr.mom i z w d
def sum (f : ℕ → Expr) : ℕ → Expr
  | 0 => 0
  | i+1 => sum f i+f i

variable (x y : ℝ) (a b d : Expr)
theorem num_eval (n : ℕ) : eval x y (OfNat.ofNat n : Expr) = (n:ℝ) := rfl
@[simp] theorem n0_eval : eval x y 0=(0:ℝ) := (num_eval x y 0).trans Nat.cast_zero
@[simp] theorem n1_eval : eval x y 1=(1:ℝ) := (num_eval x y 1).trans Nat.cast_one
@[simp] theorem n2_eval : eval x y 2=(2:ℝ) := rfl
@[simp] theorem n3_eval : eval x y 3=(3:ℝ) := rfl
@[simp] theorem n5_eval : eval x y 5=(5:ℝ) := rfl
@[simp] theorem n8_eval : eval x y 8=(8:ℝ) := rfl
@[simp] theorem n10_eval : eval x y 10=(10:ℝ) := rfl
@[simp] theorem n17_eval : eval x y 17=(17:ℝ) := rfl
@[simp] theorem n25_eval : eval x y 25=(25:ℝ) := rfl
@[simp] theorem n50_eval : eval x y 50=(50:ℝ) := rfl
@[simp] theorem n75_eval : eval x y 75=(75:ℝ) := rfl
@[simp] theorem n106_eval : eval x y 106=(106:ℝ) := rfl
@[simp] theorem n119_eval : eval x y 119=(119:ℝ) := rfl
@[simp] theorem n800_eval : eval x y 800=(800:ℝ) := rfl
@[simp] theorem nat_eval (n : ℕ) : eval x y (nat n) = (n:ℝ) := rfl
@[simp] theorem sci_eval (n : ℕ) (s : Bool) (k : ℕ) :
    eval x y (OfScientific.ofScientific n s k : Expr) =
    (OfScientific.ofScientific n s k : ℝ) := rfl
@[simp] theorem X_eval : eval x y X=x := rfl
@[simp] theorem Y_eval : eval x y Y=y := rfl
@[simp] theorem witness_eval (f : Face) : eval x y (witness f)=Compare.slopeValue f x y := rfl
@[simp] theorem root_eval : eval x y (root a)=√(eval x y a) := rfl
@[simp] theorem ex_eval : eval x y (ex a)=exp (eval x y a) := rfl
@[simp] theorem lg_eval : eval x y (lg a)=log (eval x y a) := rfl
@[simp] theorem lift_eval (i : Field) : eval x y (lift i a)=i.get (eval x y a) := rfl
@[simp] theorem heat_eval (i : ℕ) :
    eval x y (heat a b i)=Series.heat (eval x y a) (eval x y b) i := rfl
@[simp] theorem mom_eval (i : ℕ) :
    eval x y (mom a b d i)=Series.moments (eval x y a) (eval x y b) (eval x y d) i := rfl
@[simp] theorem plus_eval : eval x y (a+b) = eval x y a+eval x y b := rfl
@[simp] theorem minus_eval : eval x y (a-b) = eval x y a-eval x y b := rfl
@[simp] theorem mul_eval : eval x y (a*b) = eval x y a*eval x y b := rfl
@[simp] theorem div_eval : eval x y (a/b) = eval x y a/eval x y b := rfl
@[simp] theorem neg_eval : eval x y (-a) = -eval x y a := rfl
@[simp] theorem pow_eval (i : ℕ) : eval x y (a^i) = eval x y a^i := rfl
@[simp] theorem sum_eval (f : ℕ → Expr) (n : ℕ) :
    eval x y (sum f n) = ∑ j ∈ Finset.range n, eval x y (f j) := by
  induction n with
  | zero => simp [sum]
  | succ i ih => rw [sum,Finset.sum_range_succ,plus_eval,ih]

def radius (z : Expr) := 2.244+root (1+((z+6.8)*5/106)^2)
def succ (z : Expr) :=
  let a := z+radius z+2.244-6.8
  let k := 1-1/(21.2:Expr)^2
  (a+root (k+(a/21.2)^2))/k+6.8
def ratio (a b : Expr) := ex ((b-a)*(b+a)/50)
def full (z : Expr) (i : ℕ) := mom z z (radius z) i-mom z z (-radius (-z)) i
def odds (z w : Expr) := lg (full z 0)-lg (full w 0)+(w^2-z^2)/50

@[simp] theorem radius_eval : eval x y (radius a)=End.Ref.R (eval x y a) := by
  simp [radius,End.Ref.R]
@[simp] theorem succ_eval : eval x y (succ a)=End.Ref.N (eval x y a) := by
  rw [←Compare.successor_formula]
  simp [succ,Compare.successor]
@[simp] theorem ratio_eval : eval x y (ratio a b)=Compare.ratio (eval x y a) (eval x y b) := by
  simp [ratio,Compare.ratio]
@[simp] theorem full_eval (i : ℕ) : eval x y (full a i)=Compare.full (eval x y a) i := by
  rw [Compare.full_centered]
  simp [full]
@[simp] theorem odds_eval : eval x y (odds a b)=Compare.odds (eval x y a) (eval x y b) := by
  simp [odds,Compare.odds]

#print axioms succ_eval
#print axioms full_eval
end AppendixE.Fit.Code
