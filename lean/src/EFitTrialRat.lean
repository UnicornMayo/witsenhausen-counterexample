import EFitConvexTrial
import EFitExpRat

/-! Exact corner replay. The rational inequalities imply the real-valued
trial bound. Every successful local test is a kernel proof. -/
noncomputable section
namespace AppendixE.Fit.GT
open Real Set
set_option maxHeartbeats 3100000
set_option maxRecDepth 11000

structure QMix where
  c : ℚ
  d : ℚ
  e : ℚ
  U : ℚ
  V : ℚ
  W : ℚ

def QMix.real (B : QMix) : Mix := ⟨B.c,B.d,B.e,B.U,B.V,B.W⟩
def Qpoint (c t L x u : ℚ) := up (u+c*(x-t)^2)+up (u+c*x^2-L)
def QMix.eval (B : QMix) (t L x u : ℚ) :=
  B.U*Qpoint B.c t L x u+B.V*Qpoint B.d t L x u+B.W*Qpoint B.e t L x u

theorem Qpoint_bound (c t L x u : ℚ) : point c t L x u ≤ (Qpoint c t L x u : ℝ) := by
  have h := add_le_add (up_bound (u+c*(x-t)^2)) (up_bound (u+c*x^2-L))
  push_cast at h
  rw [Qpoint,Rat.cast_add]
  exact h

theorem QMix.bound {B : QMix} (hv : Valid B.real) (t L x u : ℚ) :
    B.real.eval t L x u ≤ (B.eval t L x u : ℝ) := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hv.signs
  rw [QMix.eval]
  push_cast
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Qpoint_bound _ _ _ _ _) h₁)
    (mul_le_mul_of_nonneg_left (Qpoint_bound _ _ _ _ _) h₂))
    (mul_le_mul_of_nonneg_left (Qpoint_bound _ _ _ _ _) h₃)

def corner (B : QMix) (A K T k δ l m h s x : ℚ) :=
  A*B.eval (h+δ-s) (l*h+m) x (k*s-1) ≤ k*K^2*T*(2*(h+δ-s)-T)

instance (B : QMix) (A K T k δ l m h s x : ℚ) : Decidable (corner B A K T k δ l m h s x) := by
  unfold corner;infer_instance

theorem replay {B : QMix} {A K T k δ l m h s x : ℚ}
    (hv : Valid B.real) (ha : 0 ≤ (A:ℝ)) (hc : corner B A K T k δ l m h s x) :
    Pass B.real A K T k δ l m h s := by
  unfold corner at hc
  have hh := Rat.cast_le (K:=ℝ) |>.mpr hc
  rw [Rat.cast_mul] at hh
  have ht := (mul_le_mul_of_nonneg_left (QMix.bound hv _ _ _ _) ha).trans hh
  push_cast at ht
  exact ⟨x,ht⟩

structure Patch where
  B : QMix
  A : ℚ
  K : ℚ
  T : ℚ
  k : ℚ
  δ : ℚ
  l : ℚ
  m : ℚ
  h₀ : ℚ
  h₁ : ℚ
  s₀ : ℚ
  s₁ : ℚ
  x₁ : ℚ
  x₂ : ℚ
  x₃ : ℚ
  x₄ : ℚ

def Patch.test (D : Patch) :=
  corner D.B D.A D.K D.T D.k D.δ D.l D.m D.h₀ D.s₀ D.x₁ ∧
  corner D.B D.A D.K D.T D.k D.δ D.l D.m D.h₀ D.s₁ D.x₂ ∧
  corner D.B D.A D.K D.T D.k D.δ D.l D.m D.h₁ D.s₀ D.x₃ ∧
  corner D.B D.A D.K D.T D.k D.δ D.l D.m D.h₁ D.s₁ D.x₄
instance (D : Patch) : Decidable D.test := by unfold Patch.test;infer_instance

theorem Patch.lower (D : Patch) (hv : Valid D.B.real) (ha : 0 ≤ (D.A:ℝ)) (hk : 0 < (D.k:ℝ))
    (hd : D.test) {h s : ℝ} (hh : h ∈ Icc (D.h₀:ℝ) D.h₁) (hs : s ∈ Icc (D.s₀:ℝ) D.s₁)
    (hs' : 0 ≤ s) (ht : 0 < h+D.δ-s) :
    D.A*s ≤ (D.K:ℝ)^2*End.binary (h+D.δ-s) (D.l*h+D.m) := by
  exact value hv (box hv ha hh hs (replay hv ha hd.1) (replay hv ha hd.2.1)
    (replay hv ha hd.2.2.1) (replay hv ha hd.2.2.2)) hk hs' ha ht

#print axioms Patch.lower
end AppendixE.Fit.GT
