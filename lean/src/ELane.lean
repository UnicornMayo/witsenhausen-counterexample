import EPackComplex

/-! Exponential characters of a rectangular array retain multiplicativity
when the row stride exceeds the combined horizontal support. -/
noncomputable section
namespace AppendixE.Lane
open Pack Bit Complex Finset
set_option maxHeartbeats 2200000

def phase (W m n : ℕ) (x y : ℝ) (i : ℕ) : ℂ :=
  Complex.exp ((((((i%W:ℕ):ℝ)-m)*Real.arccos x +
    (((i/W:ℕ):ℝ)-n)*Real.arccos y:ℝ):ℂ)*Complex.I)

theorem phase_norm (W m n : ℕ) (x y : ℝ) (i : ℕ) : ‖phase W m n x y i‖ ≤ 1 :=
  (Complex.norm_exp_ofReal_mul_I _).le

abbrev W (m : ℕ) := 4*m+1
abbrev L (m n : ℕ) := W m*(4*n+1)
abbrev origin (m n : ℕ) := m+W m*n
def Support (m n : ℕ) (p : ℕ → ℤ) :=
  ∀ i<L m n, p i ≠ 0 → i%W m≤2*m ∧ i/W m≤2*n
def val (m n : ℕ) (x y : ℝ) (p : ℕ → ℤ) :=
  Cval (lin (L m n) p) (phase (W m) m n x y)

variable {i j m n w k : ℕ} {x y : ℝ} {p q : ℕ → ℤ}

theorem origin_lt (m n : ℕ) : origin m n < L m n := by
  unfold origin L W
  have h : (4*m+1)*n ≤ (4*m+1)*(4*n) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem phase_mul (hi : i%W m≤2*m) (hj : j%W m≤2*m) (n : ℕ) (x y : ℝ) :
    phase (W m) (2*m) (2*n) x y (i+j) =
      phase (W m) m n x y i * phase (W m) m n x y j := by
  have h₀ : 0 < W m := by unfold W;omega
  have hh : i%W m+j%W m<W m := by unfold W at *;omega
  have he : i+j = (i%W m+j%W m)+W m*(i/W m+j/W m) := by
    rw [Nat.mul_add]
    have hi₁ := Nat.mod_add_div i (W m)
    have hj₁ := Nat.mod_add_div j (W m)
    omega
  rw [phase,phase,phase,←Complex.exp_add,he,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hh,Nat.add_mul_div_left _ _ h₀,Nat.div_eq_of_lt hh,zero_add]
  congr 1
  push_cast
  ring

theorem phase_shift (hi : i%W m≤2*m) (n : ℕ) (x y : ℝ) :
    phase (W m) (2*m) (2*n) x y (i+origin m n) = phase (W m) m n x y i := by
  have hw : m < W m := by unfold W;omega
  have hp : 0<W m := by omega
  have ha : origin m n % W m = m := by
    rw [origin,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]
  have hb : origin m n / W m = n := by
    rw [origin,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hw,zero_add]
  rw [phase_mul hi (show origin m n % W m≤2*m by omega)]
  have hh : phase (W m) m n x y (origin m n)=1 := by simp [phase,ha,hb]
  rw [hh,mul_one]

theorem product_val (hp : Support m n p) (hq : Support m n q) (x y : ℝ) :
    Cval (fun g => lin (L m n) p (fun i => lin (L m n) q (fun j => g (i+j))))
        (phase (W m) (2*m) (2*n) x y) = val m n x y p*val m n x y q := by
  rw [Cval.mul,val,val,Cval.lin,Cval.lin,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  by_cases h₁ : p i = 0
  · simp [h₁]
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  by_cases h₂ : q j=0
  · simp [h₂]
  rw [phase_mul (hp i (mem_range.mp hi) h₁).1 (hq j (mem_range.mp hj) h₂).1]
  ring

theorem shift_val (hp : Support m n p) (x y : ℝ) :
    Cval (fun g => lin (L m n) p (fun i => g (i+origin m n)))
        (phase (W m) (2*m) (2*n) x y) = val m n x y p := by
  change Cval (lin (L m n) p) (fun i => phase (W m) (2*m) (2*n) x y (i+origin m n)) = _
  rw [val,Cval.lin,Cval.lin]
  refine sum_congr rfl fun i hi => ?_
  by_cases h₁ : p i = 0
  · simp [h₁]
  simp only [phase_shift (hp i (mem_range.mp hi) h₁).1]

#print axioms product_val
#print axioms shift_val
end AppendixE.Lane
