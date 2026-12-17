import TiltCharge

/-!
Every admissible finite real list can be used in the Appendix C proof.
The construction keeps the index type and the given finite edge set.
The mark search is within one type, so repeated numeric mark values
at different types never require an arbitrary tie rule.
-/
namespace AppendixC.Source
open Grid Finset
noncomputable section

def GridSite.ofReal (z : ℝ) (A : Bool) (hz : |z| ≤ 24) : GridSite where
  n := ⌊20*z⌋
  a := Int.fract (20*z)
  lo := Int.fract_nonneg _
  hi := Int.fract_lt_one _
  window := by
    rw [Int.floor_add_fract, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 20)]
    linarith
  mask := A

@[simp] theorem GridSite.ofReal_site (z : ℝ) (A : Bool) (hz : |z| ≤ 24) :
    (GridSite.ofReal z A hz).site = z := by
  simp only [GridSite.site,GridSite.ofReal,Int.floor_add_fract]
  ring

@[simp] theorem GridSite.ofReal_mask (z : ℝ) (A : Bool) (hz : |z| ≤ 24) :
    (GridSite.ofReal z A hz).mask = A := rfl

namespace MarkBlend

def first (A : Bool) : ℕ := if A then 0 else 25
def last (A : Bool) : ℕ := if A then 24 else 37
def value (i : ℕ) := (mark i:ℝ)/200
def candidates (A : Bool) (x : ℝ) :=
  (Ico (first A) (last A)).filter (fun i => value i ≤ x)

lemma nonempty {A : Bool} {x : ℝ} (ha : A = true → 0 ≤ x ∧ x ≤ 0.12)
    (hc : A = false → 0.11 ≤ x ∧ x ≤ 0.34) : (candidates A x).Nonempty := by
  refine ⟨first A,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,?_⟩,?_⟩⟩
  · cases A <;> decide
  · cases A
    · have hm := (hc rfl).1
      norm_num [value, first, mark]
      linarith
    · simpa [value, first, mark] using (ha rfl).1

lemma top {A : Bool} {x : ℝ} (ha : A = true → 0 ≤ x ∧ x ≤ 0.12)
    (hc : A = false → 0.11 ≤ x ∧ x ≤ 0.34) : x ≤ value (last A) := by
  cases A
  · have hm := (hc rfl).2
    norm_num [value,last,mark]
    linarith
  · have hm := (ha rfl).2
    norm_num [value,last,mark]
    linarith

/-- Maximal lower label strictly below the last label. At the right endpoint
the mark is the upper knot of the last cell. -/
lemma bracket {A : Bool} {x : ℝ} (ha : A = true → 0 ≤ x ∧ x ≤ 0.12)
    (hc : A = false → 0.11 ≤ x ∧ x ≤ 0.34) :
    let i := (candidates A x).max' (nonempty ha hc)
    first A ≤ i ∧ i < last A ∧ value i ≤ x ∧ x ≤ value (i+1) := by
  let i := (candidates A x).max' (nonempty ha hc)
  obtain ⟨hdom,hv⟩ := mem_filter.mp (max'_mem _ (nonempty ha hc))
  obtain ⟨hl,hr⟩ := mem_Ico.mp hdom
  refine ⟨hl,hr,hv,?_⟩
  by_cases h : i+1 = last A
  · change x ≤ value (i+1)
    rw [h]; exact top ha hc
  · by_contra! he
    have hmem : i+1 ∈ candidates A x :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hl.trans (Nat.le_succ _),
        lt_of_le_of_ne (Nat.succ_le_of_lt hr) h⟩,he.le⟩
    exact Nat.not_succ_le_self i (le_max' _ _ hmem)

lemma fraction {a b x : ℝ} (h : a ≤ x) (h' : x ≤ b) :
    let t := (x-a)/(b-a)
    (0 ≤ t ∧ t ≤ 1) ∧ (1-t)*a+t*b = x := by
  by_cases he : a = b
  · have hx := le_antisymm h (h'.trans_eq he.symm)
    subst b x
    simp
  have hp := sub_pos.mpr (lt_of_le_of_ne (h.trans h') he)
  refine ⟨⟨div_nonneg (sub_nonneg.mpr h) hp.le,(div_le_one hp).mpr (by linarith)⟩,?_⟩
  linarith only [div_mul_cancel₀ (x-a) hp.ne']

end MarkBlend

structure MarkBlend (A : Bool) (x : ℝ) where
  u : Bool → Mark
  τ : ℝ
  bounds : 0 ≤ τ ∧ τ ≤ 1
  adjacent : knotPair u
  mask : ∀ b, decide ((u b).val < 25) = A
  ordered : (u true).val = (u false).val+1
  mean : (1-τ)*errMark (u false)+τ*errMark (u true) = x

def MarkBlend.ofReal (A : Bool) (x : ℝ) (ha : A = true → 0 ≤ x ∧ x ≤ 0.12)
    (hc : A = false → 0.11 ≤ x ∧ x ≤ 0.34) : MarkBlend A x := by
  let i := (candidates A x).max' (nonempty ha hc)
  have hh : first A ≤ i ∧ i < last A ∧ value i ≤ x ∧ x ≤ value (i+1) :=
    bracket ha hc
  have hl := hh.1
  have hr := hh.2.1
  have ht : (i < 25 ↔ A = true) ∧ (i+1 < 25 ↔ A = true) ∧ i+1 < 38 := by
    cases A
    · change 25 ≤ i at hl
      change i < 37 at hr
      simp [not_lt.mpr hl,not_lt.mpr (show 25 ≤ i+1 by omega)]
      omega
    · change i < 24 at hr
      simp [show i < 25 by omega,show i+1 < 25 by omega]
      omega
  let a : Mark := ⟨i,by omega⟩
  let b : Mark := ⟨i+1,ht.2.2⟩
  have htau := fraction hh.2.2.1 hh.2.2.2
  refine ⟨fun v => if v then b else a,(x-value i)/(value (i+1)-value i),
    htau.1,?_,?_,rfl,htau.2⟩
  · exact ⟨ht.1.trans ht.2.1.symm,show i ≤ i+1+1 by omega,le_rfl⟩
  · intro v
    cases v
    · change decide (i < 25) = A
      simp [ht.1]
    · change decide (i+1 < 25) = A
      simp [ht.2.1]

namespace Book
variable {I : Type*} [Fintype I]
    (z ξ : I → ℝ) (A : I → Bool) (edges : Finset (I × I))
    (hz : ∀ i, |z i| ≤ 24)
    (hA : ∀ i, A i = true → 0 ≤ ξ i ∧ ξ i ≤ 0.12)
    (hC : ∀ i, A i = false → 0.11 ≤ ξ i ∧ ξ i ≤ 0.34)
    (hsep : ∀ e ∈ edges, 3.60 < z e.2 - z e.1)
    (hsepA : ∀ e ∈ edges, A e.1 = true ∨ A e.2 = true → 4.20 < z e.2 - z e.1)

include hz hA hC hsep hsepA

def ofReal : Book I where
  A i := GridSite.ofReal (z i) (A i) (hz i)
  u i := (MarkBlend.ofReal (A i) (ξ i) (hA i) (hC i)).u
  τ i := (MarkBlend.ofReal (A i) (ξ i) (hA i) (hC i)).τ
  hτ i := (MarkBlend.ofReal (A i) (ξ i) (hA i) (hC i)).bounds
  knots i := (MarkBlend.ofReal (A i) (ξ i) (hA i) (hC i)).adjacent
  types i := (MarkBlend.ofReal (A i) (ξ i) (hA i) (hC i)).mask
  edges := edges
  sep e he := by simp only [GridSite.ofReal_site]; exact hsep e he
  sepA e he := by simp only [GridSite.ofReal_mask,GridSite.ofReal_site]; exact hsepA e he

@[simp] theorem ofReal_edges :
    (ofReal z ξ A edges hz hA hC hsep hsepA).edges = edges := rfl

@[simp] theorem ofReal_site (i : I) :
    ((ofReal z ξ A edges hz hA hC hsep hsepA).A i).site = z i :=
  GridSite.ofReal_site (z i) (A i) (hz i)

@[simp] theorem ofReal_floor (i : I) :
    ((ofReal z ξ A edges hz hA hC hsep hsepA).A i).n = ⌊20*z i⌋ := rfl

@[simp] theorem ofReal_mark (i : I) :
    (ofReal z ξ A edges hz hA hC hsep hsepA).trueMark i = ξ i :=
  (MarkBlend.ofReal (A i) (ξ i) (hA i) (hC i)).mean

@[simp] theorem ofReal_mask (i : I) :
    ((ofReal z ξ A edges hz hA hC hsep hsepA).A i).mask = A i := rfl

theorem realize :
    ∃ B : Book I, B.edges = edges ∧ (∀ i, (B.A i).site = z i) ∧
    (∀ i, B.trueMark i = ξ i) ∧ (∀ i, (B.A i).mask = A i) :=
  ⟨ofReal z ξ A edges hz hA hC hsep hsepA, rfl,
    ofReal_site z ξ A edges hz hA hC hsep hsepA,
    ofReal_mark z ξ A edges hz hA hC hsep hsepA,fun _ => rfl⟩

#print axioms realize
end Book
end
end AppendixC.Source
