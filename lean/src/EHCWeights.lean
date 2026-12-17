import EHCInitial
import EHCExp

/-! Checking the two paired recursions and the initial data for the
two one-sided sequences at each exact dyadic center. -/
noncomputable section
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open R Thermal AppendixA

theorem pair_hit {u v : R} {g : ℕ → R → R → R} {f : ℕ → ℝ}
    (hu : Hit u (f 0)) (hv : Hit v (f 1))
    (hg : ∀ j p q, Hit p (f j) → Hit q (f (j+1)) → Hit (g j p q) (f (j+2))) (n : ℕ) :
    Hit (pairRec u v g n).1 (f n) ∧ Hit (pairRec u v g n).2 (f (n+1)) := by
  induction n with
  | zero => exact ⟨hu,hv⟩
  | succ n h => exact ⟨h.2,hg n _ _ h.1 h.2⟩

theorem absM_hit (n : ℕ) : Hit (absM n) (μ n) := by
  refine (pair_hit (f:=μ) (u:=z 1) (v:=z 2*p0) (g:=fun j p _ => z (j+1)*p) ?_ ?_ ?_ n).1
  · rw [mu_zero];exact one
  · rw [mu_first]
    simpa only [Nat.cast_ofNat] using (whole 2).mul phi_hit
  intro j p _ hp _
  rw [mu_step]
  simpa only [Nat.cast_add,Nat.cast_one] using (whole (j+1)).mul hp

namespace Arg
structure Good (a : Arg) : Prop where
  gap : 6 ≤ val a.d
  tilt : |val a.l / val a.d| ≤ 1.3

variable {a : Arg} {s : R} {u : ℝ}

theorem Good.pos (h : a.Good) : 0 < val a.d := by linarith only [h.gap]

theorem Good.inv (h : a.Good) : Hit a.id0 (1/val a.d) :=
  (Numeric.point _).inv (by linarith only [h.gap])

theorem Good.log (h : a.Good) : Hit a.x (val a.l / val a.d) := by
  simpa only [Arg.x,l0,mul_one_div] using (Numeric.point a.l).mul h.inv

theorem Good.phi0 (h : a.Good) : Hit a.f0 (phi (val a.l / val a.d)) := by
  refine h.log.density ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) h.tilt 2
  rw [sq_abs] at hh
  exact hh.trans (by norm_num)

theorem Good.hermite (h : a.Good) (n : ℕ) :
    Hit (a.phiH n) (ψ n (val a.l/val a.d)) := by
  refine (pair_hit (f:=fun i => ψ i (val a.l / val a.d)) (u:=a.f0)
    (v:=a.x*a.f0) (g:=fun j p q => a.x*q-z (j+1)*p) ?_ ?_ ?_ n).1
  · simpa only [ψ,H,mul_one] using h.phi0
  · simp only [ψ,H]
    rw [mul_comm (phi _)]
    exact h.log.mul h.phi0
  intro j p q hp hq
  rw [psi_add]
  simpa only [Nat.cast_add,Nat.cast_one] using (h.log.mul hq).sub ((whole (j+1)).mul hp)

theorem Good.flanks (h : a.Good) (hs : Hit s u) (hu : u^2=1) (n : ℕ) :
    Hit (a.flank s n) (V (val a.d) (val a.l) u n) := by
  induction n with
  | zero =>
    have hx : 1 ≤ val a.d/2+u*(val a.l/val a.d) := by
      have h₁ : |u| = 1 := by rw [←sq_eq_sq₀ (abs_nonneg _) (by norm_num),sq_abs,hu,one_pow]
      have h₂ : |u*(val a.l/val a.d)| ≤ 1.3 := by rw [abs_mul,h₁,one_mul];exact h.tilt
      linarith only [h.gap,(abs_le.mp h₂).1]
    rw [V_mills h.pos hu hx]
    have ht : Hit (a.c s) (val a.d/2+u*(val a.l/val a.d)) := by
      simpa only [Arg.c,d0,Nat.cast_ofNat] using
        ((Numeric.point a.d).div (show 0<2 by decide)).add (hs.mul h.log)
    exact ((Numeric.point _).mul h.phi0).mul (mills_hit ht hx)
  | succ n ih =>
    rw [flank,flank_step h.pos hu]
    simpa only [Arg.c,d0,Nat.cast_ofNat] using
      (hs.mul (Numeric.point a.d)).mul ((h.hermite n).sub (ih.div (show 0<2 by decide)))

#print axioms Good.flanks
end Arg
end AppendixE.Series.Numeric
