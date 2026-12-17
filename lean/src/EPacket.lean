import EBitAbs
import EPackCheck

/-! Recover finite signed digits existentially from the arithmetic
expression. The parallel norm is computed directly from its value. -/
noncomputable section
namespace AppendixE.Pack
open Finset Bit
set_option maxHeartbeats 2000000

def lin (n : ℕ) (x : ℕ → ℤ) (f : ℕ → ℝ) := ∑ i ∈ range n, (x i:ℝ)*f i

variable {n w N B : ℕ} {u m : ℤ} {a : Eval}

theorem Rep.digits (h : Rep (2^w) n u m a) :
    ∃ x, spack w n x = u ∧ mass n x ≤ m ∧ ∀ f, lin n x f = a f := by
  induction h with
  | zero => exact ⟨fun _ => 0,by simp [spack],by simp [mass],by simp [lin]⟩
  | @atom i w' hi =>
    refine ⟨fun j => if i=j then w' else 0,?_,?_,?_⟩
    · simp [spack,ite_mul,hi]
    · simp [mass,apply_ite (abs : ℤ → ℤ),hi]
    intro f
    simp [lin,ite_mul,hi]
  | add _ _ ih ik =>
    obtain ⟨x,hx,hp,hf⟩ := ih
    obtain ⟨y,hy,hq,hg⟩ := ik
    refine ⟨fun i => x i+y i,by rw [spack_add,hx,hy],?_,?_⟩
    · refine le_trans ?_ (add_le_add hp hq)
      rw [mass,mass,mass,←sum_add_distrib]
      exact sum_le_sum fun i _ => abs_add_le _ _
    intro f
    simp only [lin,Int.cast_add,add_mul,sum_add_distrib]
    rw [←hf,←hg]
    rfl

theorem rep_digits (w n : ℕ) (x : ℕ → ℤ) :
    Rep (2^w) n (spack w n x) (mass n x) (lin n x) := by
  suffices ∀ s : Finset ℕ, s ⊆ range n →
      Rep (2^w) n (∑ i ∈ s, x i * (2^w:ℤ)^i) (∑ i ∈ s, |x i|)
        (fun f => ∑ i ∈ s, (x i:ℝ)*f i) from this _ (by rfl)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa only [sum_empty] using Rep.zero (B:=2^w) (n:=n)
  | @insert i s hi ih =>
    intro hs
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hs
    simpa only [sum_insert hi, Nat.cast_pow,Nat.cast_ofNat] using
      (Rep.atom (B:=2^w) (x i) (mem_range.mp h₁)).add (ih h₂)

theorem Rep.resum (h : Rep (2^(w+1)) n u m a) (hl : m < (2^w:ℤ)) :
    Rep (2^(w+1)) n u (normCode w n u) a := by
  obtain ⟨x,hx,hp,hf⟩ := h.digits
  rw [←hx,norm_eq (hp.trans_lt hl),←show lin n x = a from funext hf]
  exact rep_digits _ _ _

theorem Rep.compute (h : Rep (2^(w+1)) n u m a) (hl : m < (2^w:ℤ))
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) : |a f| ≤ (normCode w n u:ℝ) := by
  simpa only [Int.cast_natCast] using (h.resum hl).bound f hf

#print axioms Rep.resum
#print axioms Rep.compute
end AppendixE.Pack
