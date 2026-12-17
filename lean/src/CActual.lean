import CInterpolation

/-! Common rounding for arbitrary real positions and arbitrary step.
All positive label weights are compared only at consecutive integers. -/
noncomputable section
namespace GridTransfer
open AppendixC.Source Finset Real
variable {Ω I E N : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype N]
variable {η ν a : ℝ} {B : Book Ω I E η ν}
set_option maxHeartbeats 1300000

def index (η z u : ℝ) : ℤ := rounded ⌊z/η⌋ (Int.fract (z/η)) u
def roundedPos (η z u : ℝ) := η * (index η z u : ℝ)

lemma coordinate (hη : 0 < η) (z : ℝ) :
    pos η ⌊z/η⌋ (Int.fract (z/η)) = z := by
  rw [pos,Int.floor_add_fract, mul_div_cancel₀ _ hη.ne']

omit [DecidableEq I] in
theorem common_grid (hη : 0 < η) (z : I → ℝ) :
    ∃ t : Cuts, (∀ i, Draw t.law η (z i) (fun u => roundedPos η (z i) u)) ∧
      ∀ i j, Draw t.law η (z j-z i)
        (fun u => roundedPos η (z j) u - roundedPos η (z i) u) := by
  obtain ⟨t,ht⟩ := common_draw (fun i => Int.fract (z i/η))
    (fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  refine ⟨t,fun i => ?_,fun i j => ?_⟩
  · have hd := grid_draw ⌊z i/η⌋ hη.le (ht i)
    rw [coordinate hη] at hd
    exact hd
  have hd := gap_draw ⌊z i/η⌋ ⌊z j/η⌋ hη.le (ht i) (ht j)
  rw [coordinate hη,coordinate hη] at hd
  exact hd

def AdjacentRatio (η ν : ℝ) (w : ℤ → ℝ) : Prop :=
  ∀ k, w k ≤ w (k+1)*(1+ν*η) ∧ w (k+1) ≤ w k*(1+ν*η)

lemma AdjacentRatio.bound {w : ℤ → ℝ} (hw : ∀ k, 0 < w k) (hr : AdjacentRatio η ν w)
    (hη : 0 < η) (hν : 0 ≤ ν) (z t u : ℝ) :
    w (index η z t) ≤ w (index η z u) * (1+ν*η) := by
  have hh (k) : w k ≤ w k*(1+ν*η) :=
    le_mul_of_one_le_right (hw k).le (le_add_of_nonneg_right (by positivity))
  unfold index rounded
  split_ifs <;> (try simp only [add_zero]) <;> first | exact hh _ | exact (hr _).1 | exact (hr _).2

theorem moment_from_table {p : Law Ω} {d : ℝ} {D : Ω → ℝ}
    (hη : 0 < η) (hν : 0 ≤ ν) (h : Draw p η d D)
    {w : ℤ → ℝ} (hw : ∀ k, 0 < w k) (hr : AdjacentRatio η ν w)
    (z : ℝ) (t : Ω → ℝ) (b : ℝ) :
    p.avg (fun i => w (index η z (t i)) * exp (b*(D i-d))) ≤
      p.avg (fun i => w (index η z (t i))) * exp (budget η ν b) :=
  rounding_moment hη hν h (fun _ => hw _) (fun i j => hr.bound hw hη hν z (t i) (t j)) b

theorem Path.spacing_bound (P : Path B a) (e : E)
    (hη : 0 < η) (grid : Ω → I → ℤ)
    (hz : ∀ o i, P.Z o i = η*(grid o i:ℝ))
    (F : ℤ → ℝ) (price : Ω × (I → Bool) → ℝ) {H : ℝ}
    (lower : ∀ o, F (grid o.1 (B.stop e) - grid o.1 (B.start e)) ≤ price o)
    (upper : B.law.avg price ≤ H) :
    let r := (P.z (B.stop e)-P.z (B.start e))/η
    ∃ k : ℤ, (k:ℝ) ≤ r ∧ r ≤ (k:ℝ)+1 ∧ (1-(r-k))*F k+(r-k)*F (k+1) ≤ H := by
  let K := fun o : Ω × (I → Bool) => grid o.1 (B.stop e) - grid o.1 (B.start e)
  have hd : Draw B.law η ((B.edge e).d) (fun o => η*(K o:ℝ)) := by
    have he (o : Ω × (I → Bool)) : η*(K o:ℝ) = (B.edge e).D o.1 := by
      simp only [K,Int.cast_sub,P.rounded,hz,mul_sub]
    simp_rw [he]
    exact ⟨(B.p.fst (markLaw B.t B.prob) (B.edge e).D).trans (B.edge e).hD.mean,
      fun i j => (B.edge e).hD.diam _ _⟩
  rw [P.spacing] at hd
  obtain ⟨k,hk,hk',hc⟩ := GridTransfer.spacing F price hη hd lower
  exact ⟨k,hk,hk',hc.trans upper⟩

end GridTransfer
