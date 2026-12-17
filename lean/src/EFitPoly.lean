import AExp
import AFreeMoments
noncomputable section
namespace AppendixE.Fit
open Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def b2 (x : ℝ) := (x^2-1)/2
def b3 (x : ℝ) := (x^3-3*x)/6
def b4 (x : ℝ) := (x^4-6*x^2+3)/24
def f (t v x : ℝ) := b2 x + t*b3 x + v*b4 x
def fp (t v x : ℝ) := x + t*b2 x + v*b3 x
def fpp (t v x : ℝ) := 1+t*x+v*b2 x
def e (t v : ℝ) := 1+t^2/2+v^2/6
def A (t v d x : ℝ) := d*fp t v x - fpp t v x - (1+x*(d-x))*f t v x/2
def C (t v t' v' d x : ℝ) := f t v x*A t' v' d (d-x)+f t' v' (d-x)*A t v d x

def a : ℝ := 0.267
def Vert (t v : ℝ) := t=a ∧ v=a^2 ∨ t= -a ∧ v=a^2 ∨ t=0 ∧ v= -a^2

theorem df (t v x : ℝ) : HasDerivAt (f t v) (fp t v x) x := by
  have i := hasDerivAt_id' x
  have h := (((i.pow 2).sub_const 1).div_const 2).add
    ((((i.pow 3).sub (i.const_mul 3)).div_const 6).const_mul t)
  exact (h.add (((((i.pow 4).sub ((i.pow 2).const_mul 6)).add_const 3).div_const 24).const_mul v)).congr_deriv
    (by norm_num [fp,b2,b3]; ring)

theorem dfp (t v x : ℝ) : HasDerivAt (fp t v) (fpp t v x) x := by
  have i := hasDerivAt_id' x
  have h := i.add ((((i.pow 2).sub_const 1).div_const 2).const_mul t)
  exact (h.add ((((i.pow 3).sub (i.const_mul 3)).div_const 6).const_mul v)).congr_deriv
    (by norm_num [fpp,b2]; ring_nf; simp)

def Q (t v x : ℝ) := x + t*(x^2+1) + v*x^3/3 + t^2/4*(x^3+x) +
  t*v/6*(x^4+3) + v^2/36*(x^5-x^3+6*x)
def W (x : ℝ) := (-57878000*x^0 + 46206735*x^1 - 28938992*x^2 + 15402205*x^3 - 7234608*x^4 + 3080077*x^5 - 1205040*x^6 + 438867*x^7 - 149200*x^8 + 47333*x^9 - 13776*x^10 + 3575*x^11 - 784*x^12 + 135*x^13 - 16*x^14 + 1*x^15)/46206736

def H (t v d x : ℝ) := (d-x)*(f t v x)^2/2 - f t v x*fp t v x - Q t v x + e t v * W x
def E4 (x : ℝ) := 1 + x^2/2 + x^4/8 + x^6/48 + x^8/384
def E8 (x : ℝ) := E4 x + x^10/3840 + x^12/46080 + x^14/645120 + x^16/10321920
def pol (t v d V x : ℝ) := (V-e t v)*E8 x-0.4*H t v d x

theorem dQ (t v x : ℝ) : HasDerivAt (Q t v)
    (x*Q t v x-(fp t v x)^2+e t v) x := by
  have i := hasDerivAt_id' x
  have h := (i.add (((i.pow 2).add_const 1).const_mul t)).add (((i.pow 3).const_mul v).div_const 3)
  have j := (h.add (((i.pow 3).add i).const_mul (t^2/4))).add (((i.pow 4).add_const 3).const_mul (t*v/6))
  exact (j.add ((((i.pow 5).sub (i.pow 3)).add (i.const_mul 6)).const_mul (v^2/36))).congr_deriv
    (by norm_num [fp,b2,b3,e,Q]; ring)

theorem dW (x : ℝ) : HasDerivAt W
    (x*W x+1-(x-1)^16/46206736) x := by
  have i := hasDerivAt_id' x
  exact ((((((((((((((((((i.pow 0).const_mul (-57878000)).add ((i.pow 1).const_mul 46206735)).sub ((i.pow 2).const_mul 28938992)).add ((i.pow 3).const_mul 15402205)).sub ((i.pow 4).const_mul 7234608)).add ((i.pow 5).const_mul 3080077)).sub ((i.pow 6).const_mul 1205040)).add ((i.pow 7).const_mul 438867)).sub ((i.pow 8).const_mul 149200)).add ((i.pow 9).const_mul 47333)).sub ((i.pow 10).const_mul 13776)).add ((i.pow 11).const_mul 3575)).sub ((i.pow 12).const_mul 784)).add ((i.pow 13).const_mul 135)).sub ((i.pow 14).const_mul 16)).add ((i.pow 15).const_mul 1)).div_const 46206736).congr_deriv (by norm_num [W]; ring)
end AppendixE.Fit
