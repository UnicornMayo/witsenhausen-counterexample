import MBudgetBinary

/-! The binary bound in Lemma 4.3 applies to any two distinct ordered indices.
The two-target measure is dominated by the full one. -/
noncomputable section
namespace MainPaper.Budget
open MeasureTheory Finset

def duo {ι : Type} (f : ι → ℝ → ℝ) (i j : ι) : Bool → ℝ → ℝ
  | false => f i
  | true => f j

variable {ι : Type} [Fintype ι] [LinearOrder ι] {l h : ι → ℝ → ℝ} {i j : ι}

theorem Data.duo_le (d : Data l h) (hij : i < j) : ν (duo l i j) ≤ ν l := by
  apply withDensity_mono
  apply Filter.Eventually.of_forall
  intro y
  apply ENNReal.ofReal_le_ofReal
  have hs : ∑ k ∈ ({j,i} : Finset ι), l k y ≤ ∑ k, l k y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => d.pos k y)
  simpa only [total, Fintype.sum_bool, duo, sum_pair hij.ne'] using hs

theorem Data.duo (d : Data l h) (hij : i < j) : Data (duo l i j) (duo h i j) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_|_)
    · exact d.pos i
    · exact d.pos j
  · rintro (_|_)
    · exact d.int i
    · exact d.int j
  · rintro (_|_)
    · exact (d.sq i).mono_measure (d.duo_le hij)
    · exact (d.sq j).mono_measure (d.duo_le hij)

theorem Data.pair_le (d : Data l h) (hij : i < j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hg : MemLp g 2 (ν l)) :
    Binary.harmonic (Budget.duo l i j) (Budget.duo h i j) s t ≤ s * risk l h i g + t * risk l h j g := by
  have h₂ := d.duo hij
  have hi : ∀ b, Integrable (err (Budget.duo l i j) (Budget.duo h i j) b g) := by
    rintro (_|_)
    · exact d.int_err i hg
    · exact d.int_err j hg
  have he := h₂.price_le (Binary.pair_nonneg hs ht) hi
  rw [Binary.price_eq h₂ hs ht, Fintype.sum_bool, add_comm] at he
  exact he

#print axioms Data.duo
#print axioms Data.pair_le
end MainPaper.Budget
