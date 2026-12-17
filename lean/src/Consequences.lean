import Minima
import SourceNet

namespace Grid
open AppendixC.Source
variable {d : Data} {p : Rows} {Ω : Type*} [Fintype Ω]
noncomputable def scaled (c : ℤ) : ℝ := (c : ℝ)/4000000000000000000

lemma net_eq (c : ℤ) : net (c+delta) = scaled c := by
  rw [net,show delta = deduction by decide,Int.add_sub_cancel]
  norm_num [scaled,S]

lemma scaled_bound {c : ℤ} {a : ℝ} {v : ℤ}
    (h : v ≤ c) (e : (v:ℝ) = a * 4000000000000000000) : a ≤ scaled c := by
  unfold scaled
  rw [le_div_iff₀ (by norm_num), ← e]
  exact_mod_cast h

/-- The event may be a property of the draw, not just a test of its cost.
A witness is required only on a failed draw. -/
theorem Results.passing (r : Results d p) (μ : Law Ω) (c : Ω → ℤ) (pass : Ω → Bool)
    (path : ∀ o, CompleteAt d (c o)) (fail : ∀ o, pass o = false → Fail d (c o))
    (budget : μ.avg (fun o => scaled (c o)) ≤ 0.16692231009566) :
    0.2231 < μ.avg (fun o => if pass o then 1 else 0) ∧
    μ.avg (fun o => scaled (c o)) - 0.1665333834297198835 < 0.000389 := by
  exact AppendixC.Source.passing μ pass budget
    (fun o => scaled_bound (r.all.2 _ (path o)) (by norm_num))
    (fun o ho => scaled_bound (r.failures.2 _ (fail o ho)) (by norm_num))

/-- A rounded crossing is allowed to reverse orientation before testing. -/
structure Observed (d : Data) (μ : Law Ω) (c : Ω → ℤ) (u : ℝ) where
  a : Ω → V
  b : Ω → V
  eligible : ∀ o, tested (a o) (b o)
  crossed : ∀ o, Cross d (a o) (b o) (c o) ∨ Cross d (b o) (a o) (c o)
  near : ∀ i j, sep (a i) (b i) ≤ sep (a j) (b j) + 1
  mean : μ.avg (fun i => (sep (a i) (b i) : ℝ)) = 20*u

variable {μ : Law Ω} {c : Ω → ℤ} {u : ℝ}
theorem Results.inner (r : Results d p) (x : Observed d μ c u)
    (hx : ∀ i, (x.a i).1.val ≤ 575)
    (budget : μ.avg (fun o => scaled (c o)) ≤ 0.16692231009566) :
    6.341 < u ∧ 6.01 < 0.955 * (u - 3.50/76) := by
  apply inner_spacing μ (gap := fun i => (sep (x.a i) (x.b i):ℤ)) _ _ budget
  · intro i hi
    exact scaled_bound ((r.spacing _ _ _ (x.eligible i) (x.crossed i)).1 (hx i)
      (by exact_mod_cast hi)) (by norm_num)
  · intro i hi
    exact scaled_bound ((r.spacing _ _ _ (x.eligible i) (x.crossed i)).2.1 (hx i)
      (by exact_mod_cast hi)) (by norm_num)
  · simpa only [Int.cast_natCast] using x.mean
  · intro i j; exact_mod_cast x.near i j

theorem Results.outer (r : Results d p) (x : Observed d μ c u)
    (budget : μ.avg (fun o => scaled (c o)) ≤ 0.16692231009566) :
    6.156 < u ∧ 5.77 < 0.953 * (u - 7.50/76) := by
  apply outer_spacing μ (gap := fun i => (sep (x.a i) (x.b i):ℤ)) _ _ budget
  · intro i hi
    exact scaled_bound ((r.spacing _ _ _ (x.eligible i) (x.crossed i)).2.2.1
      (by exact_mod_cast hi)) (by norm_num)
  · intro i hi
    exact scaled_bound ((r.spacing _ _ _ (x.eligible i) (x.crossed i)).2.2.2
      (by exact_mod_cast hi)) (by norm_num)
  · simpa only [Int.cast_natCast] using x.mean
  · intro i j; exact_mod_cast x.near i j
#print axioms Results.passing
#print axioms Results.inner
#print axioms Results.outer
end Grid
