import SourceDraw

/-! Independent mark draws on a finite product, coupled to a shared
location draw. Every mark may have its own two surrounding knots. -/
namespace AppendixC.Source

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

noncomputable def Law.pair (p : Law Ω) (q : Law I) : Law (Ω × I) where
  w o := p.w o.1 * q.w o.2
  nonneg o := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,q.total,mul_one,p.total]

lemma Law.pair_avg (p : Law Ω) (q : Law I) (f : Ω × I → ℝ) :
    (p.pair q).avg f = p.avg (fun o => q.avg (fun i => f (o,i))) := by
  simp only [Law.avg,Law.pair,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]

lemma Law.fst (p : Law Ω) (q : Law I) (f : Ω → ℝ) :
    (p.pair q).avg (fun a => f a.1) = p.avg f := by
  rw [Law.pair_avg]
  simp only [Law.avg, ← Finset.sum_mul, q.total, one_mul]

lemma Cell.pair {p : Law Ω} (q : Law I) {h : ℝ} {e : Ω → ℝ} (H : Cell p h e) :
    Cell (p.pair q) h (fun a => e a.1) := by
  obtain ⟨he,l,r,hr,hw,hb⟩ := H
  refine ⟨(p.fst q e).trans he,l,r,hr,hw,fun a ha => hb a.1 ?_⟩
  apply lt_of_le_of_ne (p.nonneg _)
  intro hz
  change 0 < p.w a.1 * q.w a.2 at ha
  rw [← hz,zero_mul] at ha
  exact lt_irrefl 0 ha

variable [DecidableEq I]

noncomputable def bern (x : ℝ) (b : Bool) : ℝ := if b then x else 1-x

noncomputable def markLaw (t : I → ℝ) (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    Law (I → Bool) where
  w u := ∏ i, bern (t i) (u i)
  nonneg u := by
    refine Finset.prod_nonneg fun i _ => ?_
    unfold bern
    split
    · exact (ht i).1
    · exact sub_nonneg.mpr (ht i).2
  total := by
    rw [← Fintype.prod_sum (fun i => bern (t i))]
    exact Finset.prod_eq_one (fun i _ => by simp [bern])

lemma mark_marginal {t : I → ℝ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (j : I) (f : Bool → ℝ) :
    (markLaw t ht).avg (fun u => f (u j)) = (1-t j)*f false + t j*f true := by
  let g := fun i b => bern (t i) b * (if j = i then f b else 1)
  calc
    _ = ∑ u : I → Bool, ∏ i, g i (u i) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold g
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq j (fun i => f (u i))]
      rfl
    _ = ∏ i, ∑ b : Bool, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, (if j = i then (1-t i)*f false + t i*f true else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : j = i
      · simp [g,bern,h, add_comm]
      · simp [g,bern,h]
    _ = _ := Fintype.prod_ite_eq j (fun i => (1-t i)*f false + t i*f true)

lemma joint_marginal (p : Law Ω) {t : I → ℝ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (j : I) (f : Ω → Bool → ℝ) :
    (p.pair (markLaw t ht)).avg (fun a => f a.1 (a.2 j)) =
    p.avg (fun i => (1-t j)*f i false + t j*f i true) := by
  rw [Law.pair_avg]
  exact congrArg p.avg (funext fun i => mark_marginal ht j (f i))

lemma mark_centered (p : Law Ω) {t : I → ℝ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (j : I) (m : Bool → ℝ) :
    (p.pair (markLaw t ht)).avg (fun a => m (a.2 j) -
      ((1-t j)*m false+t j*m true)) = 0 := by
  rw [joint_marginal p ht j (fun _ b => m b - ((1-t j)*m false+t j*m true))]
  have hz : (1-t j)*(m false-((1-t j)*m false+t j*m true)) +
      t j*(m true-((1-t j)*m false+t j*m true)) = 0 := by ring
  simp [hz,Law.avg]

theorem mark_deduction (p : Law Ω) {t : I → ℝ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (j : I) (w penalty : Ω → Bool → ℝ) (m : Bool → ℝ)
    (hp : ∀ i b, |w i true - w i false| * |m true-m false| / 4 ≤ penalty i b) :
    (p.pair (markLaw t ht)).avg (fun a => w a.1 (a.2 j)) *
      ((1-t j)*m false+t j*m true) ≤
      (p.pair (markLaw t ht)).avg
        (fun a => w a.1 (a.2 j) * m (a.2 j) + penalty a.1 (a.2 j)) := by
  rw [joint_marginal p ht j w,
    joint_marginal p ht j (fun i b => w i b * m b + penalty i b)]
  exact mark_average p (ht j).1 (ht j).2 (fun i => hp i false) (fun i => hp i true)

end AppendixC.Source
