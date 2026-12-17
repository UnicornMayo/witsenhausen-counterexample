import Source

/-!
Bridge to signed integer costs and the four spacing tests in Shared.py.
The numerical inequalities on the output of the Bellman procedure are inputs.
-/
namespace AppendixC.Source
open MeasureTheory
variable {Ω I : Type*} [Fintype Ω] [Fintype I]

lemma Law.mono (p : Law Ω) {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) :
    p.avg f ≤ p.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

lemma Law.affine (p : Law Ω) (a b : ℝ) (f : Ω → ℝ) :
    p.avg (fun i => a + b * f i) = a + b * p.avg f := by
  unfold Law.avg
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul]
  rw [Finset.mul_sum]
  exact congrArg (a + ·) (Finset.sum_congr rfl fun _ _ => by ring)

/-- The covariance deduction for a pair of adjacent mark values.
The two incident penalties may separately exceed the minimum penalty. -/
lemma mark_covariance {t m n w u a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : |u-w| * |n-m| / 4 ≤ a) (hb : |u-w| * |n-m| / 4 ≤ b) :
    ((1-t)*w + t*u) * ((1-t)*m + t*n) ≤ (1-t)*(w*m+a) + t*(u*n+b) := by
  have hh : 0 ≤ t*(1-t) := mul_nonneg ht (sub_nonneg.mpr ht')
  have h1 := mul_le_mul_of_nonneg_left (neg_le_abs ((u-w)*(n-m))) hh
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (show t*(1-t) ≤ 1/4 by
    nlinarith [sq_nonneg (t-1/2)]) (mul_nonneg (abs_nonneg (u-w)) (abs_nonneg (n-m)))
  have h3 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')
  have h4 := mul_le_mul_of_nonneg_left hb ht
  linarith only [h1,h2,h3,h4]

/-- Integrate the preceding result over the independent location draw. -/
lemma mark_average (p : Law Ω) {w u a b : Ω → ℝ} {m n t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : ∀ i, |u i-w i| * |n-m| / 4 ≤ a i)
    (hb : ∀ i, |u i-w i| * |n-m| / 4 ≤ b i) :
    p.avg (fun i => (1-t)*w i + t*u i) * ((1-t)*m + t*n) ≤
      p.avg (fun i => (1-t)*(w i*m+a i) + t*(u i*n+b i)) := by
  unfold Law.avg
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mark_covariance ht ht' (ha i) (hb i)) (p.nonneg i)

def S : ℤ := 2000000000
def deduction : ℤ := (S-1999871702)*(S/100) + S*S/40000 + S*S/640000

noncomputable def net (gross : ℤ) : ℝ := ((gross - deduction : ℤ) : ℝ) / (S : ℝ)^2

theorem deduction_exact : deduction = 108815960000000 ∧
    (deduction : ℝ)/(S : ℝ)^2 = 0.00002720399 := by
  norm_num [deduction,S]

/-- Integer node products at scale S², plus signed auxiliary charges.
The second argument of net is already at the common squared scale. -/
lemma scale_net (hat price : I → ℤ) (extra : ℤ) :
    net ((∑ i, hat i * price i) + extra) =
      (∑ i, ((hat i : ℝ)/S)*((price i : ℝ)/S)) +
      (extra : ℝ)/(S : ℝ)^2 - 0.00002720399 := by
  unfold net
  push_cast
  rw [sub_div,add_div,Finset.sum_div,deduction_exact.2]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A complete source-and-charge ledger. The binary credits and negative
mark deductions enter as a single signed integer. -/
theorem expected_net {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (p : Law Ω) (hat : I → X → ℝ) (y : X → ℝ) (node : Ω → I → ℤ)
    (mass : I → ℤ) (extra : Ω → ℤ) (credit : ℝ)
    (hμ : μ.real Set.univ ≤ 1) (hhat : ∀ i, Integrable (hat i) μ)
    (hy : Integrable y μ)
    (hpoint : ∀ᵐ x ∂μ, ∃ (draw : Ω → ℝ) (q : Law I),
      Support p (1/20) (y x) draw ∧ q.w = (fun i => hat i x) ∧
      ∀ o, Support q (1/80) (draw o) (fun i => (node o i : ℝ) / S))
    (hmass : ∀ i, (mass i : ℝ) / S ≤ ∫ x, hat i x ∂μ)
    (hT : ∑ i, mass i = 1999871702)
    (hfloor : ∀ o i, -20000000 ≤ node o i)
    (hcharge : p.avg (fun o => (extra o : ℝ)/(S : ℝ)^2) ≤ credit) :
    p.avg (fun o => net ((∑ i, mass i * node o i) + extra o)) ≤
      (∫ x, y x ∂μ) + credit := by
  have ht : (∑ i, (mass i : ℝ) / S) = 1999871702 / 2000000000 := by
    rw [← Finset.sum_div, ← Int.cast_sum,hT]; norm_num [S]
  have hf : ∀ o i, -(1/100) ≤ (node o i : ℝ)/S := by
    intro o i
    have hh : (-20000000 : ℝ) ≤ (node o i : ℝ) := by exact_mod_cast hfloor o i
    norm_num [S]; linarith only [hh]
  have hc := transfer μ p hat y (fun o i => (node o i : ℝ)/S) _ hμ hhat hy
    hpoint hmass ht hf
  simp only [scale_net, Law.avg, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, p.total,one_mul]
  unfold Law.avg at hc hcharge
  linarith only [hc,hcharge]

/-- Constants in the shared two-ray draft, in the order unrestricted,
span failure, long-gap failure, tested short-gap failure. -/
theorem output_arithmetic :
    (666133533718879534 : ℝ)/(S : ℝ)^2 = 0.1665333834297198835 ∧
    (670407590313799669 : ℝ)/(S : ℝ)^2 = 0.16760189757844991725 ∧
    (669216139592311199 : ℝ)/(S : ℝ)^2 = 0.16730403489807779975 ∧
    (668136159851715674 : ℝ)/(S : ℝ)^2 = 0.1670340399629289185 ∧
    min (670407590313799669 : ℤ) (min 669216139592311199 668136159851715674)
      = 668136159851715674 ∧
    (167030 : ℤ) * S^2 ≤ 668136159851715674 * 1000000 := by norm_num [S]

/-- From all-path and failing-path lower prices, including the
rounding correction, infer the joint passing probability. -/
theorem passing (p : Law Ω) {cost : Ω → ℝ} (pass : Ω → Bool)
    (hcost : p.avg cost ≤ 0.16692231009566)
    (hlo : ∀ i, 0.1665333834297198835 ≤ cost i)
    (hbad : ∀ i, pass i = false → 0.1670340399629289185 ≤ cost i) :
    0.2231 < p.avg (fun i => if pass i then 1 else 0) ∧
    p.avg cost - 0.1665333834297198835 < 0.000389 := by
  have h : p.avg (fun i => 0.1670340399629289185 +
          (0.1665333834297198835-0.1670340399629289185)*(if pass i then 1 else 0)) ≤
          p.avg cost := by
    apply p.mono
    intro i
    cases hi : pass i
    · simpa using hbad i hi
    · norm_num; linarith only [hlo i]
  rw [p.affine _ _ (fun i => if pass i then 1 else 0)] at h
  constructor <;> linarith only [h,hcost]

/-- Any two draws have index difference at most one. If an index ≤ k
occurs, the higher price forces k+1 to occur. The cost is then bounded
below by a single affine function of the drawn gap. -/
theorem spacing (p : Law Ω) {gap : Ω → ℤ} {cost : Ω → ℝ} {d a b U : ℝ} {k : ℤ}
    (hmean : p.avg (fun i => (gap i : ℝ)) = 20*d)
    (hadj : ∀ i j, gap i ≤ gap j + 1)
    (hcost : p.avg cost ≤ U) (hhi : U < a) (hlo : b ≤ U)
    (hA : ∀ i, gap i ≤ k → a ≤ cost i)
    (hB : ∀ i, gap i = k+1 → b ≤ cost i) :
    (k:ℝ) + (a-U)/(a-b) ≤ 20*d := by
  have hab : 0 < a-b := by linarith
  by_cases hk : ∀ i, k+1 ≤ gap i
  · have hl : (k:ℝ) + 1 ≤ p.avg (fun i => (gap i : ℝ)) :=
      law_floor p (fun i => by exact_mod_cast hk i)
    have hf := (div_le_one hab).mpr (show a-U ≤ a-b by linarith)
    linarith
  push Not at hk
  obtain ⟨i,hi⟩ := hk
  have hex : ∃ j, k < gap j := by
    by_contra! h
    exact (not_le.mpr hhi) ((law_floor p fun j => hA j (h j)).trans hcost)
  obtain ⟨j,hj⟩ := hex
  have h : p.avg (fun o => (a + (k:ℝ)*(a-b)) + (b-a) * (gap o : ℝ)) ≤ p.avg cost := by
    apply p.mono
    intro o
    have h1 := hadj o i
    have h2 := hadj j o
    have hor : gap o = k ∨ gap o = k+1 := by omega
    rcases hor with ho|ho
    · rw [ho]; linarith only [hA o ho.le]
    · rw [ho,Int.cast_add,Int.cast_one]; linarith only [hB o ho]
  rw [p.affine _ _ (fun i => (gap i : ℝ)),hmean] at h
  rw [← le_sub_iff_add_le',div_le_iff₀ hab]
  linarith only [h,hcost]

theorem inner_spacing (p : Law Ω) {gap : Ω → ℤ} {cost : Ω → ℝ} {d : ℝ}
    (hmean : p.avg (fun i => (gap i : ℝ)) = 20*d)
    (hadj : ∀ i j, gap i ≤ gap j + 1)
    (hcost : p.avg cost ≤ 0.16692231009566)
    (hA : ∀ i, gap i ≤ 126 → 0.167030 ≤ cost i)
    (hB : ∀ i, gap i = 127 → 0.166900 ≤ cost i) :
    6.341 < d ∧ 6.01 < 0.955 * (d - 3.50/76) := by
  have h := spacing p hmean hadj hcost (a:=0.167030) (b:=0.166900)
    (k:=126) (by norm_num) (by norm_num) hA hB
  norm_num at h
  constructor <;> linarith

theorem outer_spacing (p : Law Ω) {gap : Ω → ℤ} {cost : Ω → ℝ} {d : ℝ}
    (hmean : p.avg (fun i => (gap i : ℝ)) = 20*d)
    (hadj : ∀ i j, gap i ≤ gap j + 1)
    (hcost : p.avg cost ≤ 0.16692231009566)
    (hA : ∀ i, gap i ≤ 123 → 0.166934 ≤ cost i)
    (hB : ∀ i, gap i = 124 → 0.166850 ≤ cost i) :
    6.156 < d ∧ 5.77 < 0.953 * (d - 7.50/76) := by
  have h := spacing p hmean hadj hcost (a:=0.166934) (b:=0.166850)
    (k:=123) (by norm_num) (by norm_num) hA hB
  norm_num at h
  constructor <;> linarith

end AppendixC.Source
