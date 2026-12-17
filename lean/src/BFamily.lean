import BGeometry
import BSpacing
import Mathlib.Data.Fintype.Sort

/-! Enumerating the retained sites. The floor map is used only to prove
finiteness. The increasing enumeration retains the original real sites. -/
noncomputable section
namespace AppendixB
open AppendixA Set
set_option maxHeartbeats 1450000

variable {g : ℝ → ℝ} {I : Type*} {m n z w ξ η : ℝ} {A C : Bool}

private theorem nested (hz : z ∈ uIcc m 0) (hw : w ∈ uIcc m 0) :
    z ∈ uIcc m w ∨ w ∈ uIcc m z := by
  rcases le_total m 0 with h|h
  · rw [uIcc_of_le h] at hz hw
    rcases le_total z w with a|a
    · exact Or.inl (mem_uIcc.mpr (Or.inl ⟨hz.1,a⟩))
    · exact Or.inr (mem_uIcc.mpr (Or.inl ⟨hw.1,a⟩))
  rw [uIcc_of_ge h] at hz hw
  rcases le_total z w with a|a
  · exact Or.inr (mem_uIcc.mpr (Or.inr ⟨a,hw.2⟩))
  · exact Or.inl (mem_uIcc.mpr (Or.inr ⟨a,hz.2⟩))

theorem unique_site (hz : Site g m A z ξ) (hw : Site g m C w η) :
    z = w ∧ A = C ∧ ξ = η := by
  cases A <;> cases C <;> simp only [Site,Bool.false_eq_true,↓reduceIte] at hz hw
  · obtain ⟨_,_,_,rfl,rfl⟩ := hz
    obtain ⟨_,_,_,rfl,rfl⟩ := hw
    exact ⟨rfl,rfl,rfl⟩
  · linarith only [hz.2.1,hw.2.1]
  · linarith only [hz.2.1,hw.2.1]
  · obtain ⟨_,_,hz,ez,_,_,_,rfl,uz⟩ := hz
    obtain ⟨_,_,hw,ew,_,_,_,rfl,uw⟩ := hw
    have he : z = w := (nested hz hw).elim (fun h => uw z h ez) (fun h => (uz w h ew).symm)
    exact ⟨he,rfl,congrArg (mark g) he⟩

theorem Family.apart_type1 (Z : Family g I) (hg : Estimator g) {i j : I}
    (hne : i ≠ j) (h : Z.A i = true ∨ Z.A j = true) : 4.2 < |Z.z i-Z.z j| := by
  obtain ⟨m,hm⟩ := Z.actual i
  obtain ⟨n,hn⟩ := Z.actual j
  have hmn : m ≠ n := by
    rintro rfl
    have hv := Z.apart i j hne
    rw [(unique_site hm hn).1,sub_self,abs_zero] at hv
    norm_num at hv
  exact (site_spacing hg hm hn hmn).2 h

def kept (g : ℝ → ℝ) : Set ℝ :=
  {z | |z| ≤ 24 ∧ ∃ m A ξ, Site g m A z ξ}

namespace Enumeration

def index (z : kept g) : Fin 14 :=
  ⟨⌊(z.val+24)*5/18⌋₊, by
    obtain ⟨hz,hw⟩ := abs_le.mp z.property.1
    apply (Nat.floor_lt (by linarith : 0 ≤ (z.val+24)*5/18)).mpr
    norm_num
    linarith⟩

theorem separated (hg : Estimator g) {z w : kept g} (hne : z ≠ w) :
    3.6 < |z.val-w.val| := by
  obtain ⟨m,_,_,hm⟩ := z.property.2
  obtain ⟨n,_,_,hn⟩ := w.property.2
  apply (site_spacing hg hm hn _).1
  rintro rfl
  exact hne (Subtype.ext (unique_site hm hn).1)

theorem injective (hg : Estimator g) : Function.Injective (index (g:=g)) := by
  intro z w he
  have h : ⌊(z.val+24)*5/18⌋₊ = ⌊(w.val+24)*5/18⌋₊ := congrArg Fin.val he
  have hz := Nat.floor_le (show 0 ≤ (z.val+24)*5/18 by linarith [(abs_le.mp z.property.1).1])
  have hw := Nat.floor_le (show 0 ≤ (w.val+24)*5/18 by linarith [(abs_le.mp w.property.1).1])
  have hz' := Nat.lt_floor_add_one ((z.val+24)*5/18)
  have hw' := Nat.lt_floor_add_one ((w.val+24)*5/18)
  rw [h] at hz hz'
  by_contra hne
  exact (separated hg hne).not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem ordered (hg : Estimator g) {n : ℕ} (e : Fin n ≃o kept g) :
    ∃ Z : Family g (Fin n), StrictMono Z.z := by
  have h (i : Fin n) : ∃ m A ξ, Site g m A (e i).val ξ := (e i).property.2
  choose m a ξ hs using h
  refine ⟨⟨fun i => (e i).val, a, ξ, fun i => ⟨m i, hs i⟩,fun i => (e i).property.1,
    fun i j hij => separated hg (e.injective.ne hij), ?_⟩,?_⟩
  · intro v hl hp
    obtain ⟨b,w,r,hw⟩ := hg.site hl hp
    refine ⟨b,w,r,hw,?_⟩
    intro hw'
    let y : kept g := ⟨w,hw',v,b,r,hw⟩
    exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩
  · exact (Subtype.strictMono_coe _).comp e.strictMono

end Enumeration

theorem family_bounded (hg : Estimator g) :
    ∃ (n : ℕ) (Z : Family g (Fin n)), n ≤ 14 ∧ StrictMono Z.z := by
  let _ := Fintype.ofInjective Enumeration.index (Enumeration.injective hg)
  obtain ⟨Z,hZ⟩ := Enumeration.ordered hg (Fintype.orderIsoFinOfCardEq (kept g) rfl)
  have hc := Fintype.card_le_of_injective _ (Enumeration.injective hg)
  rw [Fintype.card_fin] at hc
  exact ⟨_,Z,hc,hZ⟩

theorem family_exists (hg : Estimator g) :
    ∃ (n : ℕ) (Z : Family g (Fin n)), StrictMono Z.z := by
  obtain ⟨n,Z,_,h⟩ := family_bounded hg
  exact ⟨n,Z,h⟩

#print axioms unique_site
#print axioms Family.apart_type1
#print axioms family_bounded
#print axioms family_exists
end AppendixB
