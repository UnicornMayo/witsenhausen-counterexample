import EFitHeatCenter
import EFitHeatAtomic

/-! Exact analytic meaning of inputs(d,L). The derivative entries
refer to the signed local log ratio, on either orientation. -/
noncomputable section
namespace AppendixE.Fit.Heat
open Real MeasureTheory AppendixA
set_option maxHeartbeats 4800000
set_option maxRecDepth 9800

theorem parity (d L : ℝ) {i : ℕ} (hi : i ≤ 5) :
    Series.heat d (-L) i = Series.heat d L i * (-1)^i := by
  have hp (x : ℝ) : Series.H i (-x) = Series.H i x * (-1)^i := by
    interval_cases i <;> norm_num [Series.H] <;> ring
  rw [Series.heat,Series.heat,div_mul_eq_mul_div,←integral_mul_const,
    ←integral_neg_eq_self (fun y => phi y*Series.H i y*Space.K (d*y- -L)) volume]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [hp,show d*(-x)- -L= -(d*x-L) by ring,Space.K_neg,
    show phi (-x)=phi x by simp [phi]]
  ring

def coeff (d L σ : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*Series.heat d L j*σ^j/2^(i-j)

theorem coeff_unsigned {d : ℝ} (hd : 0 < d) (L : ℝ) {i : ℕ} (hi : i ≤ 5) :
    coeff d L 1 i = Q d i L := by
  have he : coeff d L 1 i =
      ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*heat d j L/2^(i-j) := by
    apply Finset.sum_congr rfl;intro j hj
    rw [one_pow,mul_one,heat_eq hd L (show j ≤ 5 by have := Finset.mem_range.mp hj;omega)]
  rw [he]
  interval_cases i <;> norm_num [Finset.sum_range_succ,Nat.choose,heat,mix] <;> ring

theorem coeff_eq {d σ : ℝ} (hd : 0 < d) (hσ : σ=1 ∨ σ= -1) (L : ℝ)
    {i : ℕ} (hi : i ≤ 5) : coeff d L σ i = Q d i (σ*L) := by
  rcases hσ with rfl|rfl
  · rw [one_mul,coeff_unsigned hd L hi]
  rw [neg_one_mul,←coeff_unsigned hd (-L) hi]
  apply Finset.sum_congr rfl;intro j hj
  rw [one_pow,mul_one,parity _ _ (show j ≤ 5 by have := Finset.mem_range.mp hj;omega)]
  ring

structure Input where
  a : ℝ
  α : ℝ
  β : ℝ
  α' : ℝ
  β' : ℝ
  c : ℝ
  c' : ℝ

def truth (d L : ℝ) : Input :=
  ⟨Price.atomic d L, End.Heat.alpha d L, End.Heat.beta d L,
   deriv (End.Heat.alpha d) L,deriv (End.Heat.beta d) L,Price.rate L,-exp (-L)/800⟩

def inputs (d L σ : ℝ) : Input :=
  let q := coeff d L σ
  let val := fun i : ℕ => U d (σ*L) * d^i / i.factorial *
    (d^2*(q i-q (i+1))-2*i*q (i-1))
  let slope := fun i : ℕ => U d (σ*L)*d^i/i.factorial *
    (-d^2*(q (i+1)-q (i+2))+2*i*q i)
  let t := exp (-(σ*L))
  ⟨val 0,val 2,val 3,slope 2,slope 3,(1+t)/800,-t/800⟩

theorem inputs_eq {d σ : ℝ} (hd : 0 < d) (hσ : σ=1 ∨ σ= -1) (L : ℝ) :
    inputs d L σ = truth d (σ*L) := by
  have hh := U_pos d (σ*L)
  have hc := fun (i : ℕ) (hi : i ≤ 5) => coeff_eq hd hσ L hi
  unfold inputs truth Price.rate
  norm_num [Nat.factorial]
  rw [atomic,second,third,grad_alpha hd,grad_beta hd,
    hc 0 (by decide),hc 1 (by decide),hc 2 (by decide),hc 3 (by decide),
    hc 4 (by decide),hc 5 (by decide)]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold Q <;> norm_num [herm] <;> field_simp <;> ring

#print axioms inputs_eq
end AppendixE.Fit.Heat
