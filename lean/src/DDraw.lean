import DPassing

/-! Elementary consequences of an actual passing draw in Appendix C.
The common threshold keeps the error in any difference of two sites
strictly below one grid spacing, including draws at a threshold. -/
noncomputable section
namespace AppendixD.Draw
open AppendixA AppendixB AppendixC.Source Grid
set_option maxHeartbeats 1600000

theorem rounding (A : GridSite) {θ : ℝ} (hθ : 0 ≤ θ) :
    |(A.draw θ : ℝ)/20-A.site| < 1/20 := by
  unfold GridSite.draw rounded GridSite.site
  have hl := A.lo
  have hu := A.hi
  rw [abs_lt]
  split <;> push_cast <;> constructor <;> linarith

theorem difference (A B : GridSite) (θ : ℝ) :
    |((B.draw θ : ℝ)-(A.draw θ : ℝ))/20-(B.site-A.site)| < 1/20 := by
  unfold GridSite.draw rounded GridSite.site
  have ha := A.lo
  have hb := A.hi
  have hc := B.lo
  have hd := B.hi
  rw [abs_lt]
  split_ifs <;> push_cast <;> constructor <;> linarith

variable {n : ℕ} {g : ℝ → ℝ} {Z : Family g (Fin (n+1))}
variable {B : Book (Fin (n+1))} {o : B.Outcome}

theorem center_eq (B : Book (Fin (n+1))) (o : B.Outcome) (i : Fin (n+1)) :
    Grid.center (B.vertex o i).1.val = (B.A i).draw (B.threshold o.1) :=
  GridSite.v_center _ _ _ _

theorem point (hr : Z.Realizes B) (o : B.Outcome) (i : Fin (n+1)) :
    |(Grid.center (B.vertex o i).1.val : ℝ)/20-Z.z i| < 1/20 := by
  rw [center_eq,←hr.2.1 i]
  exact rounding _ (B.nonneg o.1)

theorem gap (hr : Z.Realizes B) (o : B.Outcome) (i j : Fin (n+1)) :
    |((Grid.center (B.vertex o j).1.val : ℝ)-(Grid.center (B.vertex o i).1.val : ℝ))/20-
        (Z.z j-Z.z i)| < 1/20 := by
  rw [center_eq,center_eq,←hr.2.1 i,←hr.2.1 j]
  exact difference _ _ _

theorem labels (hr : Z.Realizes B) (o : B.Outcome) (i : Fin (n+1)) :
    (decide ((B.vertex o i).2.val < 25)) = Z.A i ∧
    Z.ξ i ≤ (Grid.mark (Book.nextLabel (B.vertex o i).2.val) : ℝ)/200 := by
  rw [←hr.2.2.1 i,←hr.2.2.2 i]
  exact ⟨B.types i (o.2 i),B.trueMark_le i (o.2 i)⟩

theorem endpoint (ho : ¬ B.Violates 0 (Fin.last n) o) :
    (B.vertex o 0).1.val < 330 ∧ 630 < (B.vertex o (Fin.last n)).1.val :=
  ⟨not_le.mp fun h => ho (.inl h),not_le.mp fun h => ho (.inr (.inl h))⟩

theorem directed (hr : Z.Realizes B) (ho : ¬ B.Violates 0 (Fin.last n) o)
    {i j : Fin (n+1)} (hij : i.val+1 = j.val) :
    (Grid.tested (B.vertex o i) (Grid.mirror (B.vertex o j)) →
     Grid.passes (B.vertex o i) (Grid.mirror (B.vertex o j))) ∧
    (Grid.tested (Grid.mirror (B.vertex o j)) (B.vertex o i) →
     Grid.passes (Grid.mirror (B.vertex o j)) (B.vertex o i)) := by
  have he : (i,j) ∈ B.edges := by rw [hr.1]; exact OrderedList.mem_edges.mpr hij
  exact ⟨fun ht => Classical.byContradiction fun hh => ho (.inr (.inr ⟨(i,j),he,.inl ⟨ht,hh⟩⟩)),
    fun ht => Classical.byContradiction fun hh => ho (.inr (.inr ⟨(i,j),he,.inr ⟨ht,hh⟩⟩))⟩

#print axioms gap
#print axioms labels
#print axioms directed
end AppendixD.Draw

namespace AppendixD.Passing
open AppendixA AppendixB AppendixC.Source

variable {n : ℕ} {g : ℝ → ℝ} {Z : Family g (Fin (n+1))}
variable {B : Book (Fin (n+1))} {m : Fin (n+1) → ℝ}

def LabelLimit (k : ℕ) (e : ℝ) :=
  (k ≤ 27 → e ≤ 0.17) ∧ (k ≤ 25 → e ≤ 0.13) ∧ (k ≤ 24 → e ≤ 0.11)

theorem label_limit (hc : Centers Z m) (hr : Z.Realizes B) (o : B.Outcome) (i : Fin (n+1)) :
    LabelLimit (B.vertex o i).2.val (risk g (m i)) := by
  obtain ⟨hA,hξ⟩ := AppendixD.Draw.labels hr o i
  have hs := hc.site i
  by_cases h : (B.vertex o i).2.val < 25
  · rw [decide_eq_true h] at hA
    simp only [Site,←hA] at hs
    exact ⟨fun _ => by linarith only [hs.2.1],fun _ => by linarith only [hs.2.1],fun _ => hs.2.1⟩
  rw [decide_eq_false h] at hA
  simp only [Site,←hA,Bool.false_eq_true,↓reduceIte] at hs
  rw [hs.2.2.2.2] at hξ
  have hb {c : ℕ} (hl : (B.vertex o i).2.val ≤ c) (hc : c ≤ 27) :
      risk g (m i) ≤ ((22+4*((c:ℝ)+1-25))/200) := by
    refine hξ.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    have he : Grid.mark (Book.nextLabel (B.vertex o i).2.val) ≤ 22+4*((c:ℤ)+1-25) := by
      unfold Book.nextLabel Grid.mark
      simp only [Bool.or_eq_true,beq_iff_eq]
      split_ifs <;> omega
    exact_mod_cast he
  exact ⟨fun h' => (hb h' le_rfl).trans (by norm_num),
    fun h' => (hb h' (by omega)).trans (by norm_num),fun h' => by omega⟩

theorem direct_limit {a b : Grid.V} {e : ℝ}
    (hd : Grid.tested a b → Grid.passes a b) (hl : LabelLimit b.2.val e) :
    Direct (Grid.center a.1.val) (-(Grid.center b.1.val)) e := by
  unfold Direct Grid.center
  intro hi hj
  have ht : Grid.tested a b := by unfold Grid.tested; omega
  obtain ⟨hx,hy,hz⟩ := hd ht
  unfold Grid.sep at hx hy
  have h₁ : 117 ≤ 960-(a.1.val+b.1.val) := by split_ifs at hx <;> omega
  have h₂ : 960-(a.1.val+b.1.val) ≤ 150 := by split_ifs at hy <;> omega
  have h₃ : b.2.val ≤ 27 := by split_ifs at hz <;> omega
  refine ⟨by omega,by omega,hl.1 h₃,?_,?_,?_⟩
  · intro hu
    exact ⟨by split_ifs at hx <;> omega,by split_ifs at hy <;> omega,
      hl.2.1 (by split_ifs at hz <;> omega)⟩
  · intro hu
    exact hl.2.2 (by split_ifs at hz <;> omega)
  intro hu
  split_ifs at hy <;> omega

theorem center_mirror (v : Grid.V) :
    Grid.center (Grid.mirror v).1.val = -Grid.center v.1.val := by
  simp only [Grid.mirror,Grid.center]
  omega

theorem draw_all (hc : Centers Z m) (hr : Z.Realizes B) (o : B.Outcome)
    (ho : ¬ B.Violates 0 (Fin.last n) o) :
    Draw Z m (fun i => Grid.center (B.vertex o i).1.val) := by
  obtain ⟨h₀,h₁⟩ := AppendixD.Draw.endpoint ho
  refine ⟨by unfold Grid.center; omega,by unfold Grid.center; omega,
    AppendixD.Draw.point hr o,?_⟩
  intro i j hij
  have he : (i,j) ∈ B.edges := by rw [hr.1]; exact OrderedList.mem_edges.mpr hij
  have hs := B.allowed o (i,j) he
  obtain ⟨hf,hb⟩ := AppendixD.Draw.directed hr ho hij
  constructor
  · simp only [Grid.ok,Grid.sep,Grid.mirror] at hs
    unfold Grid.center
    omega
  · rw [abs_sub_comm]
    exact AppendixD.Draw.gap hr o i j
  · have h := direct_limit hf (label_limit hc hr o j)
    rwa [center_mirror,neg_neg] at h
  have h := direct_limit hb (label_limit hc hr o i)
  rwa [center_mirror] at h

theorem draw (hc : Centers Z m) (hr : Z.Realizes B) (o : B.Outcome)
    (_hop : 0 < B.law.w o) (ho : ¬ B.Violates 0 (Fin.last n) o) :
    ∃ d, Draw Z m d := ⟨_,draw_all hc hr o ho⟩

#print axioms label_limit
#print axioms direct_limit
#print axioms draw_all
#print axioms draw
end AppendixD.Passing
