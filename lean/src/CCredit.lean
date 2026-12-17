import CTilt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open AppendixC.Source Finset Real MeasureTheory
noncomputable section
namespace GridTransfer
variable {Ω J : Type*} [Fintype Ω] [Fintype J]
variable {p : Law Ω} {q : Law J} {η d ν : ℝ} {D : Ω → ℝ} {M : Ω → ℝ → ℝ}
variable (K L : Kernel p q η ν d D M)

def reduced (o : Ω × J) (y : ℝ) :=
  M o.1 y * Tilt.harmonic (K.raw o y) (L.raw o y)

def full (y : ℝ) := Tilt.harmonic (K.original y) (L.original y)

/-- Both densities contain the spacing squared. The common factor may vanish. -/
theorem overlap (hη : 0 < η) (hν : 0 ≤ ν) (h : Draw p η d D) (y : ℝ) :
    (p.pair q).avg (fun o => reduced K L o y) ≤ full K L y := by
  let u := K.original y
  let v := L.original y
  have hu : 0 < u := K.orig_pos y
  have hv : 0 < v := L.orig_pos y
  let t := u/(u+v)
  calc
    _ ≤ (p.pair q).avg (fun o => (1-t)^2 * (M o.1 y * K.raw o y) + t^2 * (M o.1 y * L.raw o y)) := by
      apply Law.mono
      intro o
      have hh := Tilt.harmonic_le (u := K.raw o y) (v := L.raw o y)
        (mul_pos (K.pos o) (exp_pos _)) (mul_pos (L.pos o) (exp_pos _)) t
      unfold reduced
      linarith only [mul_le_mul_of_nonneg_left hh (K.damp o.1 y).1]
    _ ≤ (1-t)^2 * u + t^2 * v := by
      rw [show ∀ (P : Law (Ω × J)) (f g : Ω × J → ℝ),
            P.avg (fun o => f o + g o) = P.avg f + P.avg g from
          fun P f g => by simp only [Law.avg, mul_add, sum_add_distrib], avg_scale, avg_scale]
      exact add_le_add (mul_le_mul_of_nonneg_left (K.endpoint hη hν h y) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (L.endpoint hη hν h y) (sq_nonneg _))
    _ = _ := by
      change _ = u*v/(u+v)
      unfold t
      field_simp
      ring

theorem credit (hη : 0 < η) (hν : 0 ≤ ν) (h : Draw p η d D)
    (hi : ∀ o, Integrable (reduced K L o)) (hf : Integrable (full K L))
    {price : Ω × J → ℝ} (hprice : ∀ o, price o ≤ ∫ y, reduced K L o y) :
    (p.pair q).avg price ≤ ∫ y, full K L y := by
  have hint := fun o (_ : o ∈ univ) => (hi o).const_mul ((p.pair q).w o)
  refine ((p.pair q).mono hprice).trans ?_
  have hb := integral_mono (integrable_finsetSum univ hint) hf (overlap K L hη hν h)
  rw [integral_finsetSum univ hint] at hb
  simp only [integral_const_mul] at hb
  exact hb

/-- Normalization of the midpoint overlap in eq:bridge. -/
theorem midpoint (d x y w v : ℝ) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    Tilt.harmonic (w * exp (log (d^2*x))) (v * exp (log (d^2*y))) =
      d^2 * Tilt.harmonic (w*x) (v*y) := by
  rw [exp_log (by positivity), exp_log (by positivity)]
  unfold Tilt.harmonic
  rw [show w*(d^2*x)+v*(d^2*y) = d^2*(w*x+v*y) by ring, div_eq_mul_inv, mul_inv]
  field_simp

structure Edge (p : Law Ω) (q : Law J) (η ν : ℝ) (w v : Ω × J → ℝ) where
  d : ℝ
  D : Ω → ℝ
  hD : Draw p η d D
  M : Ω → ℝ → ℝ
  left : Kernel p q η ν d D M
  right : Kernel p q η ν d D M
  hleft : left.w = w
  hright : right.w = v
  price : Ω × J → ℝ
  lower : ∀ o, price o ≤ ∫ y, reduced left right o y
  intReduced : ∀ o, Integrable (reduced left right o)
  intFull : Integrable (full left right)

def Edge.value {w v} (e : Edge p q η ν w v) := ∫ y, full e.left e.right y

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
structure Book (Ω I E : Type*) [Fintype Ω] [Fintype I] [DecidableEq I] (η ν : ℝ) where
  p : Law Ω
  t : I → ℝ
  prob : ∀ i, 0 ≤ t i ∧ t i ≤ 1
  mark : I → Bool → ℝ
  weight : I → Ω → Bool → ℝ
  fee : I → Ω → Bool → ℝ
  cov : ∀ i j b, |weight i j true - weight i j false| *
    |mark i true - mark i false| / 4 ≤ fee i j b
  start : E → I
  stop : E → I
  edge : ∀ e, Edge p (markLaw t prob) η ν (fun o => weight (start e) o.1 (o.2 (start e)))
    (fun o => weight (stop e) o.1 (o.2 (stop e)))

namespace Book
variable (B : Book Ω I E η ν)
def law := B.p.pair (markLaw B.t B.prob)
def xi (i : I) := (1-B.t i)*B.mark i false + B.t i * B.mark i true
def w (i : I) := B.law.avg (fun o => B.weight i o.1 (o.2 i))
def cost (o : Ω × (I → Bool)) :=
  (∑ e, (B.edge e).price o) -
    ∑ i, (B.weight i o.1 (o.2 i) * B.mark i (o.2 i) + B.fee i o.1 (o.2 i))
def exactCost := (∑ e, (B.edge e).value) - ∑ i, B.w i * B.xi i

theorem compare (hη : 0 < η) (hν : 0 ≤ ν) : B.law.avg B.cost ≤ B.exactCost := by
  have he (e : E) : B.law.avg (B.edge e).price ≤ (B.edge e).value :=
    credit _ _ hη hν (B.edge e).hD (B.edge e).intReduced (B.edge e).intFull (B.edge e).lower
  have hv (i : I) := mark_deduction B.p B.prob i (B.weight i) (B.fee i) (B.mark i) (B.cov i)
  unfold cost exactCost
  simp only [Law.avg, mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset I))]
  exact sub_le_sub (sum_le_sum fun e _ => he e) (sum_le_sum fun i _ => hv i)
end Book
end GridTransfer
