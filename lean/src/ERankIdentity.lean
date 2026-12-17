import EVariation

/-! Directional form of the rank-two correction, in the three
mass coordinates. The second group uses its own log ratio. -/
noncomputable section
namespace AppendixE.Rank
open Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

variable (w : Primitive) (p q r l u v t k m n : ℝ)
def part (a b L : ℝ) := w.P b L - w.P a L
def fixed (a b L U V : ℝ) := V^2*w.X b L - U^2*w.X a L
def linear (a b L U V h : ℝ) :=
  V*w.S b L - U*w.S a L + h*(w.H b L-w.H a L)
def extra (a b L U V h j : ℝ) :=
  2*h*(V*w.L b L-U*w.L a L)+h^2*(w.Z b L-w.Z a L)+j*(w.H b L-w.H a L)

theorem varying {a b L : ℝ → ℝ} {U V h j x : ℝ}
    (ha : Two a x U 0) (hb : Two b x V 0) (hl : Two L x h j) :
    Two (fun y => part w (a y) (b y) (L y)) x
      (linear w (a x) (b x) (L x) U V h)
      (fixed w (a x) (b x) (L x) U V + extra w (a x) (b x) (L x) U V h j) := by
  apply ((w.path hb hl).sub (w.path ha hl)).adjust <;>
    simp only [linear,fixed,extra] <;> ring

def fbar (a b L κ : ℝ) := ((w.Z b L-w.Z a L)+(w.H b L-w.H a L))/κ
def centered (a b L κ x : ℝ) :=
  ((b-a)*w.L x L - (w.H b L-w.H a L))/κ

theorem centering {a b L U V h j κ : ℝ} (hk : κ ≠ 0) (hm : 0 < b-a)
    (hj : 2*((V-U)/(b-a))*h + j = h^2) :
    extra w a b L U V h j =
      κ*(fbar w a b L κ*h^2+
        2*h/(b-a)*(V*centered w a b L κ b - U*centered w a b L κ a)) := by
  unfold extra fbar centered
  rw [show j = h^2-2*((V-U)/(b-a))*h by linarith only [hj]]
  field_simp
  ring

def H (m n p q s : ℝ) := -p/m + (1/m+1/n)*q-s/n
def average (m n a b : ℝ) := (a+(m/n)*b)/(1+m/n)
def T (m n p q s z a b c d : ℝ) :=
  -p/m*(z-a) + (1/m+1/n)*q*(z-average m n b c)-s/n*(z-d)

theorem combine (m n p q s z a b c d : ℝ) (hm : 0 < m) (hn : 0 < n) :
    T m n p q s z a b c d = H m n p q s * z - ((q*b-p*a)/m-(s*d-q*c)/n) := by
  have hu : (1/m+1/n)*average m n b c = b/m+c/n := by
    unfold average
    field_simp
  unfold T H
  linear_combination -q*hu

theorem rank_two (w₁ w₂ : Primitive) {a b c L κ p q s h j : ℝ}
    (hk : κ ≠ 0) (hm : 0 < b-a) (hn : 0 < c-b)
    (hh : h = (q-p)/(b-a) - (s-q)/(c-b))
    (hj : j = ((s-q)/(c-b))^2-((q-p)/(b-a))^2) :
    let T₀ := T (b-a) (c-b) p q s ((1-fbar w₁ a b L κ-fbar w₂ b c (-L) κ)/2)
      (centered w₁ a b L κ a) (centered w₁ a b L κ b)
      (centered w₂ b c (-L) κ b) (centered w₂ b c (-L) κ c)
    let H₀ := H (b-a) (c-b) p q s;
    -κ*h^2 + extra w₁ a b L p q h j + extra w₂ b c (-L) q s (-h) (-j) =
      -κ*(H₀*T₀+T₀*H₀) := by
  have h₁ : 2*((q-p)/(b-a))*h + j = h^2 := by rw [hh,hj];ring
  have h₂ : 2*((s-q)/(c-b))*(-h) + -j = (-h)^2 := by rw [hh,hj];ring
  have he : H (b-a) (c-b) p q s = h := by
    rw [hh]; unfold H; ring
  dsimp only
  rw [centering w₁ hk hm h₁,centering w₂ hk hn h₂,combine _ _ _ _ _ _ _ _ _ _ hm hn,he]
  ring

#print axioms rank_two
end AppendixE.Rank
