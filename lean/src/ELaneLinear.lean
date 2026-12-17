import ELaneBall

/-! Signed linear combinations with packed coefficients. -/
noncomputable section
namespace AppendixE.Lane
open Pack Bit Complex Finset
set_option maxHeartbeats 2200000

variable {F : Format} {x y s t : ℝ} {a b : Ball} {p q : ℕ → ℤ}
  {m n w : ℕ}

def Ball.add (a b : Ball) : Ball := ⟨a.u+b.u,a.r+b.r⟩
def Ball.neg (a : Ball) : Ball := ⟨-a.u,a.r⟩
def Ball.times (c : ℤ) (a : Ball) : Ball := ⟨c*a.u, |c| * a.r⟩
def Ball.widen (a : Ball) (r : ℤ) : Ball := ⟨a.u,a.r+r⟩

theorem val_add (m n : ℕ) (x y : ℝ) (p q : ℕ → ℤ) :
    val m n x y (fun i => p i+q i) = val m n x y p + val m n x y q := by
  simp only [val,Cval.lin,Int.cast_add,add_mul,sum_add_distrib]

theorem val_scale (m n : ℕ) (x y : ℝ) (p : ℕ → ℤ) (c : ℤ) :
    val m n x y (fun i => c*p i) = c*val m n x y p := by
  simp only [val,Cval.lin,Int.cast_mul,mul_assoc,mul_sum]

theorem spack_scale (w n : ℕ) (p : ℕ → ℤ) (c : ℤ) :
    spack w n (fun i => c*p i) = c*spack w n p := by
  simp only [spack,mul_sum,mul_assoc]

theorem mass_scale (n : ℕ) (p : ℕ → ℤ) (c : ℤ) :
    mass n (fun i => c*p i) = |c| * mass n p := by
  simp only [mass,abs_mul,mul_sum]

theorem mass_add (n : ℕ) (p q : ℕ → ℤ) :
    mass n (fun i => p i+q i) ≤ mass n p + mass n q := by
  rw [mass,mass,mass,←sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

theorem Support.add (h : Support m n p) (k : Support m n q) :
    Support m n (fun i => p i+q i) := by
  intro i hi he
  by_cases h₀ : p i=0
  · exact k i hi (by simpa [h₀] using he)
  exact h i hi h₀

theorem Support.scale (h : Support m n p) (c : ℤ) : Support m n (fun i => c*p i) := by
  intro i hi he
  exact h i hi fun hz => he (by simp [hz])

theorem Format.Holds.add (ha : F.Holds x y a s) (hb : F.Holds x y b t)
    (hs : F.size a+F.size b < cap F.w) : F.Holds x y (a.add b) (s+t) := by
  obtain ⟨p,hp,hm,hu,h₁⟩ := ha
  obtain ⟨q,hq,hj,hv,h₂⟩ := hb
  refine ⟨_,hp.add hq,lt_of_le_of_lt (mass_add _ _ _) ?_,?_,?_⟩
  · rw [mass_eq hm hu,mass_eq hj hv];exact hs
  · rw [spack_add,hu,hv];rfl
  simp only [Ball.add,val_add,ofReal_add,add_mul,Int.cast_add]
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem Format.Holds.times (ha : F.Holds x y a s) (c : ℤ)
    (hs : |c| * F.size a < cap F.w) : F.Holds x y (a.times c) (c*s) := by
  obtain ⟨p,hp,hm,hu,h₁⟩ := ha
  refine ⟨_,hp.scale c,?_,?_,?_⟩
  · rw [mass_scale,mass_eq hm hu];exact hs
  · rw [spack_scale,hu];rfl
  simp only [Ball.times,val_scale,ofReal_mul,ofReal_intCast,mul_assoc,←mul_sub,norm_mul,
    Complex.norm_intCast,Int.cast_mul,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)

theorem Format.Holds.neg (ha : F.Holds x y a s) : F.Holds x y a.neg (-s) := by
  have hs : F.size a < cap F.w := by
    obtain ⟨p,_,hm,hu,_⟩ := ha
    rw [Format.size,←mass_eq hm hu];exact hm
  simpa [Ball.times,Ball.neg] using ha.times (-1) (by simpa)

theorem Format.Holds.widen (ha : F.Holds x y a s) {r : ℤ}
    (h : |t-s| *F.D ≤ (r:ℝ)) : F.Holds x y (a.widen r) t := by
  obtain ⟨p,hp,hm,hu,h₁⟩ := ha
  refine ⟨p,hp,hm,hu,?_⟩
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  have hh : ‖((t:ℂ)-s)*F.D‖ ≤ (r:ℝ) := by
    rw [norm_mul,←ofReal_sub,norm_real,Real.norm_eq_abs,Complex.norm_intCast,abs_of_pos hd]; exact h
  rw [show (t:ℂ)*F.D-val F.m F.n x y p =
    ((s:ℂ)*F.D-val F.m F.n x y p) + ((t:ℂ)-s)*F.D by ring]
  simp only [Ball.widen,Int.cast_add]
  exact (norm_add_le _ _).trans (add_le_add h₁ hh)

#print axioms Format.Holds.add
#print axioms Format.Holds.times
#print axioms Format.Holds.widen
end AppendixE.Lane
