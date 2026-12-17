import MOrderedCompress
import MOrderedSum
import MOrderedSharp

/-! Theorem 2.1. The finite array is the prefix [0,n) of a sequence.
Only those entries are compared or constrained. -/
noncomputable section
namespace MainPaper.Ordered
open Finset
set_option maxHeartbeats 1700000

def Asc (g : ℕ → ℝ) (n : ℕ) := ∀ l r, l ≤ r → r < n → g l ≤ g r
def ceiling (w g : ℕ → ℝ) (i j : ℕ) :=
  cap (w i) (mass w (Ico (i+1) j)) (w j) (g i) (g j)
def Attained (w g : ℕ → ℝ) (n i j : ℕ) : Prop :=
  ∃ f, Asc f n ∧ (∀ k, k ≤ i ∨ j ≤ k → f k = g k) ∧ Γ w f i j = ceiling w g i j

variable {n i j : ℕ} {w g : ℕ → ℝ}

theorem mass_nonneg (hw : ∀ k, 0 ≤ w k) (s : Finset ℕ) : 0 ≤ mass w s :=
  sum_nonneg fun k _ => hw k

theorem gamma_le (hw : ∀ k, 0 ≤ w k) (hg : Asc g n) (hij : i < j) (hj : j < n) :
    0 ≤ Γ w g i j ∧ Γ w g i j ≤ ceiling w g i j := by
  rw [compress w g hw hij]
  exact form_bounds (hw i) (mass_nonneg hw _) (hw j) (middle_range (fun k _ => hw k) hg hj)

theorem adjacent (hw : ∀ k, 0 ≤ w k) (g : ℕ → ℝ) (i : ℕ) :
    Γ w g i (i+1) = w i*w (i+1)*(g (i+1)-g i)^2/(w i+w (i+1)) := by
  rw [compress w g hw (Nat.lt_succ_self i),Ico_self,show mass w ∅ = 0 by simp [mass],
    form_zero,cap,mul_zero,add_zero]

theorem attain (hw : ∀ k, 0 ≤ w k) (hg : Asc g n) (hij : i < j) (hj : j < n) :
    Attained w g n i j := by
  obtain ⟨h,hx,hy,he⟩ := form_sharp (hw i) (mass_nonneg hw (Ico (i+1) j)) (hw j)
    (hg i j hij.le hj)
  have ho (k : ℕ) (hk : k ≤ i ∨ j ≤ k) : replace g i j h k = g k := by
    rw [replace,ite_eq_right (by omega)]
  refine ⟨replace g i j h,replace_order hg hj hx hy,ho,?_⟩
  rw [compress _ _ hw hij,ho i (Or.inl le_rfl),ho j (Or.inr le_rfl),ceiling]
  by_cases hz : mass w (Ico (i+1) j) = 0
  · rw [hz,form_zero]
  rw [replace_mean hz,he]

theorem prefix_loss (hw : ∀ i < n, 0 ≤ w i) {s : Finset ℕ}
    (hs : ∀ k ∈ s, k < n) (g : ℕ → ℝ) :
    loss (fun k => max (w k) 0) g s = loss w g s ∧
    best (fun k => max (w k) 0) g s = best w g s := by
  have hl : loss (fun k => max (w k) 0) g s = loss w g s := by
    ext h
    exact sum_congr rfl fun k hk => by simp only [max_eq_left (hw k (hs k hk))]
  have hm : mean (fun k => max (w k) 0) g s = mean w g s := by
    unfold mean mass
    congr 1
    · exact sum_congr rfl fun k hk => by simp only [max_eq_left (hw k (hs k hk))]
    exact sum_congr rfl fun k hk => max_eq_left (hw k (hs k hk))
  exact ⟨hl,by rw [best,hl,hm,best]⟩

theorem neighbors (hw : ∀ i < n, 0 ≤ w i) (hg : Asc g n) :
    (∀ l r, r ≤ n → IsLeast (Set.range (loss w g (Ico l r))) (R w g l r)) ∧
    best w g (range n) = (∑ j ∈ range n, ∑ i ∈ range j, Γ w g i j) ∧
    ∀ i j, i < j → j < n →
      0 ≤ Γ w g i j ∧ Γ w g i j ≤ ceiling w g i j ∧
      Attained w g n i j ∧ (j = i+1 → Γ w g i j = ceiling w g i j) := by
  let u := fun k => max (w k) 0
  have hu : ∀ k, 0 ≤ u k := fun _ => le_max_right _ _
  have hp (l r : ℕ) (hr : r ≤ n) (f : ℕ → ℝ) := prefix_loss hw (s:=Ico l r)
    (fun _ hk => lt_of_lt_of_le (mem_Ico.mp hk).2 hr) f
  refine ⟨fun l r hr => ?_,telescope w g n,?_⟩
  · rw [R,← (hp l r hr g).1,← (hp l r hr g).2]
    exact minimum u g hu _
  intro i j hij hj
  have hΓ (f : ℕ → ℝ) : Γ u f i j = Γ w f i j := by
    unfold Γ R u
    rw [(hp i (j+1) hj f).2,(hp i j hj.le f).2,(hp (i+1) (j+1) hj f).2,(hp (i+1) j hj.le f).2]
  have he : ceiling u g i j = ceiling w g i j := by
    have hm : mass u (Ico (i+1) j) = mass w (Ico (i+1) j) := by
      exact sum_congr rfl fun k hk => max_eq_left (hw k ((mem_Ico.mp hk).2.trans hj))
    rw [ceiling,hm,ceiling,show u i = w i from max_eq_left (hw i (hij.trans hj)),
      show u j = w j from max_eq_left (hw j hj)]
  have ht := gamma_le hu hg hij hj
  rw [he,hΓ] at ht
  refine ⟨ht.1,ht.2,?_,?_⟩
  · obtain ⟨f,h₁,h₂,h₃⟩ := attain hu hg hij hj
    exact ⟨f,h₁,h₂,(hΓ f).symm.trans (h₃.trans he)⟩
  intro h
  rw [← hΓ,← he,h,adjacent hu,ceiling,cap,Ico_self,show mass u ∅ = 0 by simp [mass],
    mul_zero,add_zero]

#print axioms neighbors
#print axioms adjacent
end MainPaper.Ordered
