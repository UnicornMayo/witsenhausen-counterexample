import EFitHeatPower

/-! Hermite moments of the shifted Gaussian density. In this basis the
log-odds derivative is just a shift by one index. -/
noncomputable section
namespace AppendixE.Fit.Heat
open Real MeasureTheory AppendixA Odds.Arc End.Heat
set_option maxHeartbeats 2800000
set_option maxRecDepth 8400

def herm (d : ℝ) : ℕ → ℝ → ℝ
  | 0 => m d 0
  | 1 => m d 1
  | 2 => fun L => m d 2 L-m d 0 L
  | 3 => fun L => m d 3 L-3*m d 1 L
  | 4 => fun L => m d 4 L-6*m d 2 L+3*m d 0 L
  | 5 => fun L => m d 5 L-10*m d 3 L+15*m d 1 L
  | _ => fun _ => 0

def Q (d : ℝ) (i : ℕ) (L : ℝ) := herm d i L / (U d L * d^i)

variable {d : ℝ}

theorem herm_d (hd : 0 < d) (L : ℝ) (i : ℕ) (hi : i ≤ 4) :
    HasDerivAt (herm d i) (-herm d (i+1) L / d) L := by
  let h := recurrence hd L
  interval_cases i
  · refine (h 0).congr_deriv ?_;norm_num [herm]
  · refine (h 1).congr_deriv ?_;norm_num [herm]
  · refine ((h 2).sub (h 0)).congr_deriv ?_;norm_num [herm];ring
  · refine ((h 3).sub ((h 1).const_mul 3)).congr_deriv ?_;norm_num [herm];ring
  refine (((h 4).sub ((h 2).const_mul 6)).add ((h 0).const_mul 3)).congr_deriv ?_
  norm_num [herm];ring

theorem Q_d (hd : 0 < d) (L : ℝ) (i : ℕ) (hi : i ≤ 4) :
    HasDerivAt (Q d i) (Q d i L/2-Q d (i+1) L) L := by
  have := U_pos d L
  refine ((herm_d hd L i hi).div ((U_deriv d L).mul_const (d^i)) (by positivity)).congr_deriv ?_
  unfold Q;rw [pow_succ]
  field_simp
  ring

theorem Q_zero (d : ℝ) : Q d 0=heat₀ d := by
  ext L
  rw [Q,herm,m0,pow_zero,mul_one,mul_div_cancel_left₀ _ (U_pos _ _).ne']

theorem q_eq (hd : 0 < d) (L : ℝ) (i : ℕ) :
    U d L * d^i * Q d i L = herm d i L := by
  unfold Q;have := U_pos d L;field_simp

def mix (v : ℕ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => v 0
  | 1 => v 1+a*v 0
  | 2 => v 2+2*a*v 1+a^2*v 0
  | 3 => v 3+3*a*v 2+3*a^2*v 1+a^3*v 0
  | 4 => v 4+4*a*v 3+6*a^2*v 2+4*a^3*v 1+a^4*v 0
  | 5 => v 5+5*a*v 4+10*a^2*v 3+10*a^3*v 2+5*a^4*v 1+a^5*v 0
  | _ => 0

def heat (d : ℝ) (i : ℕ) (L : ℝ) := mix (fun j => Q d j L) (-1/2) i

theorem heat_zero (d : ℝ) : heat d 0 = heat₀ d := Q_zero _

theorem heat_d (hd : 0 < d) (L : ℝ) (i : ℕ) (hi : i ≤ 4) :
    HasDerivAt (heat d i) (-heat d (i+1) L) L := by
  have h₀ := Q_d hd L 0 (by decide)
  have h₁ := Q_d hd L 1 (by decide)
  have h₂ := Q_d hd L 2 (by decide)
  have h₃ := Q_d hd L 3 (by decide)
  have h₄ := Q_d hd L 4 (by decide)
  let a : ℝ := -1/2
  interval_cases i
  · refine h₀.congr_deriv ?_;norm_num [heat,mix];ring
  · refine (h₁.add (h₀.const_mul a)).congr_deriv ?_;norm_num [heat,mix,a];ring
  · refine ((h₂.add (h₁.const_mul (2*a))).add (h₀.const_mul (a^2))).congr_deriv ?_
    norm_num [heat,mix,a];ring
  · refine (((h₃.add (h₂.const_mul (3*a))).add (h₁.const_mul (3*a^2))).add
      (h₀.const_mul (a^3))).congr_deriv ?_
    norm_num [heat,mix,a];ring
  refine ((((h₄.add (h₃.const_mul (4*a))).add (h₂.const_mul (6*a^2))).add
    (h₁.const_mul (4*a^3))).add (h₀.const_mul (a^4))).congr_deriv ?_
  norm_num [heat,mix,a];ring

#print axioms heat_d
end AppendixE.Fit.Heat
