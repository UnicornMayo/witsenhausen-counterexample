import RaySound
import Bellman
namespace Grid
set_option maxHeartbeats 800000
def Good (d : Data) : Prop := ∀ a b x y, estimate (rates d a b) x y ≤ credit (rates d a b).samples x y
variable {d : Data} {p : Rows} {a b : V}

theorem sep_symm (a b : V) : sep a b = sep b a := by
  unfold sep
  omega
theorem ok_symm : ok a b → ok b a := by
  simp only [ok, sep_symm a b]
  tauto
theorem key_eq (h : key a = key b) : a = b := by
  unfold key at h
  ext <;> omega
theorem gap_symm (d : Data) (a b : V) : gap d a b = gap d b a := by
  rcases lt_trichotomy (key a) (key b) with h|h|h
  · simp [gap, h.le, not_le.mpr h]
  · rw [key_eq h]
  · simp [gap, h.le, not_le.mpr h]
theorem target_symm (d : Data) (p : Rows) (a b : V) : target d p a b = target d p b a := by
  unfold target
  omega

def graph (d : Data) : OrderedPath.Model V where
  rank v := v.1.val
  edge a b := ok a (mirror b)
  forward := by
    intro i j h
    simp only [ok, sep, mirror] at h
    omega
  node := fee d
  left v := right d (mirror v)
  right := right d
  gap a b := gap d a (mirror b)
  empty := empty

theorem perSite (h : sweep d p = true) (a : V) : single d p a = true := by
  simp only [sweep, List.all_eq_true, Bool.and_eq_true] at h
  exact (h _ (List.mem_finRange a.1)).1 _ (List.mem_finRange a.2)
theorem perCell (h : sweep d p = true) (i j : Pos) : cells d p i j = true := by
  simp only [sweep, List.all_eq_true, Bool.and_eq_true] at h
  exact (h _ (List.mem_finRange i)).2 _ (List.mem_finRange j)

theorem site (h : sweep d p = true) (a : V) :
    fee d (mirror a) = fee d a ∧
    pot p a ≤ right d (mirror a) + fee d a ∧
    finish p a.1 ≤ pot p a + right d a ∧ globalNet+delta ≤ pot p a + right d a ∧
    (a.1.val ≤ 630 → spanNet+delta ≤ pot p a + right d a) := by
  have H := perSite h a
  simp only [single, Bool.and_eq_true, decide_eq_true_eq] at H
  exact H.1

theorem fast_sound (good : Good d) (hc : sep a b < 200) (h : fast d p a b = true) :
    target d p a b ≤ pot p a + pot p b + raw d a b := by
  have hz := good a b (d.atV a).w (d.atV b).w
  simp only [fast] at h
  simp only [raw, not_le.mpr hc, ↓reduceIte]
  by_cases hl : 160 ≤ sep a b
  · simp only [hl, ↓reduceIte, decide_eq_true_eq] at h ⊢
    omega
  · simp only [hl, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    omega

theorem ordered_pair (good : Good d) (h : sweep d p = true) (he : ok a b)
    (hk : key a ≤ key b) :
    target d p a b ≤ pot p a + pot p b + gap d a b := by
  have hab : a.1.val ≤ b.1.val := by unfold key at hk; omega
  have hg : a.1.val + b.1.val + 72 ≤ 960 := by unfold ok sep at he; omega
  have hn : ¬ (960 < a.1.val + b.1.val + 72 ∨ b.1.val < a.1.val) := by omega
  have H := perCell h a.1 b.1
  simp only [cells, hn, ↓reduceIte] at H
  simp only [gap, hk, ↓reduceIte]
  by_cases hl : a.1.val + b.1.val + 200 ≤ 960
  · simp only [hl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at H
    have ha := (H.2 a.2 (List.mem_finRange _)).1
    have hb := (H.2 b.2 (List.mem_finRange _)).2.1
    change demand d p a ≤ pot p a + right d a + finish p b.1 - empty at ha
    change demand d p b ≤ pot p b + right d b + finish p a.1 - empty at hb
    have hnneg := (H.2 b.2 (List.mem_finRange _)).2.2
    have need0 := H.1
    have fa := (site h a).2.2.1
    have fb := (site h b).2.2.1
    have hl' : 200 ≤ sep a b := by unfold sep; omega
    simp only [raw, hl', ↓reduceIte, target, need, tested, sep_symm b a]
    simp only [Int.max_le]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> split_ifs <;> omega
  · simp only [hl, ↓reduceIte, List.all_eq_true] at H
    have HH : atPair d p a b = true :=
      H _ (List.mem_finRange a.2) _ (List.mem_finRange b.2)
    simp only [atPair, he, hk, and_self, ↓reduceIte] at HH
    exact fast_sound good (by unfold sep; omega) HH

theorem all_pairs (good : Good d) (h : sweep d p = true) (he : ok a b) :
    target d p a b ≤ pot p a + pot p b + gap d a b := by
  rcases le_total (key a) (key b) with hl|hr
  · exact ordered_pair good h he hl
  rw [target_symm, Int.add_comm (pot p a), gap_symm]
  exact ordered_pair good h (ok_symm he) hr

/-- No assumptions on the hint generator, split order or parent choices. -/
theorem bellman (good : Good d) (h : sweep d p = true) :
    OrderedPath.Bellman (graph d) (pot p) := by
  constructor
  · intro i
    exact (site h i).2.1
  · intro i j he
    have H := all_pairs good h (show ok i (mirror j) from he)
    simp only [target, Int.max_le, demand, mirror_inv] at H
    change pot p j ≤ pot p i + gap d i (mirror j) + fee d j
    omega
  · intro j
    have H := perSite h j
    simp only [single, Bool.and_eq_true] at H
    have hz := H.2
    split at hz
    · exact Or.inl (of_decide_eq_true hz)
    · have e := of_decide_eq_true hz
      exact Or.inr ⟨_, e⟩

theorem reflection (h : sweep d p = true) :
    OrderedPath.Reflection (graph d) mirror := by
  constructor
  · exact mirror_inv
  · intro a b he
    change ok (mirror b) (mirror (mirror a))
    rw [mirror_inv]
    exact ok_symm he
  · intro a b
    change gap d (mirror b) (mirror (mirror a)) = _
    rw [mirror_inv]
    exact gap_symm _ _ _
  · exact fun i => (site h i).1
  · intro a
    change right _ (mirror (mirror a)) = _
    rw [mirror_inv]
    rfl

end Grid
