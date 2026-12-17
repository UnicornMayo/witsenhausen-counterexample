import EOddsScale
import EReserve
import ELossTable

/-! The first inequality of (cut-loss) in normalized units. The
four entries of V are the two oriented endpoint values in each group.
Dividing U* by C gives the four entries of score. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixD.Force
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

abbrev Values := Fin 4 → ℝ
def vector (c : Cuts) (v : Values) : Cuts :=
  ![-(v 0)/leftMass c, v 1/leftMass c+v 2/rightMass c, -(v 3)/rightMass c]
def base (c : Cuts) := vector c (fun _ => 1)
def correction (c : Cuts) (z : ℝ) (v : Values) := vector c (fun i => z-v i)
def score (z : ℝ) (v : Values) : Values := fun i => 5/8 + 4/5*(z-v i)

def loss (c D : Cuts) (v : Values) := ∑ i, γ (c i)*vector c v i^2 / D i
def charge (A B Y L : ℝ) := A + B*exp (-L/2) + Y*exp (L/2)
def aCost (P S : ℝ) (D : Cuts) (v : Values) := P*v 0^2/D 0 + S*v 3^2/D 2
def bCost (Q : ℝ) (D : Cuts) (v : Values) := Q*v 1^2/D 1
def yCost (Q : ℝ) (D : Cuts) (v : Values) := Q*v 2^2/D 1

variable {m n x y i j u w z P Q S : ℝ} {c D : Cuts} {v : Values}

theorem major_eq (c : Cuts) (z : ℝ) (v : Values) :
    Rank.major (base c) (correction c z v) = vector c (score z v) := by
  ext a
  fin_cases a <;> norm_num [Rank.major,base,correction,vector,score] <;> ring

private theorem split_square (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    (x/m+y/n)^2 ≤ (1/m+1/n)*(x^2/m+y^2/n) := by
  have hh : 0 ≤ (x-y)^2/(m*n) := by positivity
  apply le_of_sub_nonneg
  exact hh.trans_eq (by field_simp; ring)

theorem weighted (hm : 0 < leftMass c) (hn : 0 < rightMass c)
    (hd : ∀ i, 0 < D i) (h : Density c P Q S) (v : Values) :
    relative (leftMass c) (rightMass c) * loss c D v ≤
      charge (aCost P S D v) (bCost Q D v) (yCost Q D v) (logRatio c) := by
  let m := leftMass c
  let n := rightMass c
  let r := relative m n
  have hr : 0 < r := relative_pos hm _
  have hm' : r = m * exp (-logRatio c/2) := rfl
  have hn' : r = n * exp (logRatio c/2) := relative_swap hm hn
  have h₁ : r * (γ (c 0) * (-(v 0)/m)^2/D 0) ≤ P*v 0^2/D 0 := by
    rw [show r * (γ (c 0) * (-(v 0)/m)^2/D 0) = Rp c*v 0^2/D 0 by
      rw [hm',Rp]
      unfold m
      have := hd 0
      field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.first (sq_nonneg _)) (hd 0).le
  have h₃ : r * (γ (c 2) * (-(v 3)/n)^2/D 2) ≤ S*v 3^2/D 2 := by
    rw [show r * (γ (c 2) * (-(v 3)/n)^2/D 2) = Rs c*v 3^2/D 2 by
      rw [hn',Rs]
      unfold n
      have := hd 2
      field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.last (sq_nonneg _)) (hd 2).le
  have h₂ : r * (γ (c 1) * (v 1/m + v 2/n)^2/D 1) ≤
      Q*v 1^2/D 1*exp (-logRatio c/2) + Q*v 2^2/D 1*exp (logRatio c/2) := by
    have hx : r*(v 1^2/m+v 2^2/n) =
        v 1^2*exp (-logRatio c/2)+v 2^2*exp (logRatio c/2) := by
      rw [mul_add]
      congr 1
      · rw [hm']; unfold m; field_simp
      rw [hn']; unfold n; field_simp
    have hv : 0 ≤ r*(v 1^2/m+v 2^2/n) := by rw [hx]; positivity
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (split_square hm hn (v 1) (v 2))
        (gamma_pos (c 1)).le) (hd 1).le) hr.le).trans
    calc
      _ = Rq c * (r*(v 1^2/m+v 2^2/n))/D 1 := by
        unfold Rq m n; ring
      _ ≤ Q * (r*(v 1^2/m+v 2^2/n))/D 1 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.middle hv) (hd 1).le
      _ = _ := by rw [hx]; ring
  rw [loss,Fin.sum_univ_three,charge,aCost,bCost,yCost]
  change r * (γ (c 0) * (-(v 0)/m)^2/D 0 + γ (c 1) * (v 1/m + v 2/n)^2/D 1 +
    γ (c 2) * (-(v 3)/n)^2/D 2) ≤ _
  linarith only [h₁,h₂,h₃]

#print axioms weighted
end AppendixE.Odds
