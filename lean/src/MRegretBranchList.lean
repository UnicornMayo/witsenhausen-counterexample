import MRegretBranchJump

/-! Enumerating the switches over two consecutive runs of branches.
The cover property ensures that every tie between the exterior centers
is recorded, including the switches adjoining a nearest center. -/
noncomputable section
namespace MainPaper.Cross
open AppendixA AppendixB AppendixD Set Filter Topology
set_option maxHeartbeats 1800000

structure JumpCover (S g : ℝ → ℝ) (a b : ℝ) {n : ℕ} (J : Fin n → Jump) : Prop where
  actual : ∀ i, ∃ x y, a ≤ x ∧ y ≤ b ∧ CentralEdge S g x y (J i)
  first : ∃ i y, CentralEdge S g a y (J i)
  last : ∃ i x, CentralEdge S g x b (J i)
  sep : ∀ i k, i < k → 5 < (J k).x - (J i).x
  covers : ∀ z ∈ Icc a b, (¬ ∃! s, Minimum g z s) → ∃ i, (J i).x = z

variable {S g : ℝ → ℝ} {a b c U V : ℝ} {n m : ℕ} {J : Fin n → Jump} {K : Fin m → Jump}

namespace JumpCover

theorem one (hj : Junction S g a b U) :
    ∃ J : Fin 1 → Jump, JumpCover S g a b J := by
  obtain ⟨j,h⟩ := central_edge_of_junction hj
  refine ⟨fun _ => j,fun _ => ⟨_,_,le_rfl,le_rfl,h⟩,⟨0,b,h⟩,⟨0,a,h⟩,?_,?_⟩
  · intro i k hlt
    exact (hlt.ne (Subsingleton.elim i k)).elim
  intro z hz he
  refine ⟨0,Eq.symm (by_contra fun hne => he (h.junction.only z hz hne))⟩

theorem lt (hj : JumpCover S g a b J) : a < b := by
  obtain ⟨i,_,_⟩ := hj.first
  obtain ⟨x,y,hx,hy,h⟩ := hj.actual i
  exact hx.trans_lt (h.junction.adjacent.ordered.trans_le hy)

theorem append (hj : JumpCover S g a b J) (hk : JumpCover S g b c K) (hs : SharpGap g) :
    JumpCover S g a c (Fin.append J K) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (m:=n) (n:=m) ?_ ?_ i
    · intro k
      obtain ⟨x,y,hx,hy,h⟩ := hj.actual k
      rw [Fin.append_left]
      exact ⟨x,y,hx,hy.trans hk.lt.le,h⟩
    intro k
    obtain ⟨x,y,hx,hy,h⟩ := hk.actual k
    rw [Fin.append_right]
    exact ⟨x,y,hj.lt.le.trans hx,hy,h⟩
  · obtain ⟨i,y,h⟩ := hj.first
    exact ⟨Fin.castAdd m i,y,by rwa [Fin.append_left]⟩
  · obtain ⟨i,x,h⟩ := hk.last
    exact ⟨Fin.natAdd n i,x,by rwa [Fin.append_right]⟩
  · intro i
    refine Fin.addCases (m:=n) (n:=m) ?_ ?_ i
    · intro p k
      refine Fin.addCases (m:=n) (n:=m) ?_ ?_ k
      · intro q hpq
        rw [Fin.append_left,Fin.append_left]
        exact hj.sep p q hpq
      intro q _
      rw [Fin.append_left,Fin.append_right]
      obtain ⟨_,y,_,hy,h⟩ := hj.actual p
      obtain ⟨x,_,hx,_,h'⟩ := hk.actual q
      exact h.distance h' hs (hy.trans hx)
    intro p k
    refine Fin.addCases (m:=n) (n:=m) ?_ ?_ k
    · intro q hpq
      rw [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at hpq
      omega
    intro q hpq
    rw [Fin.append_right,Fin.append_right]
    exact hk.sep p q ((Fin.natAdd_lt_natAdd_iff _).mp hpq)
  intro z hz he
  rcases le_total z b with h|h
  · obtain ⟨i,hi⟩ := hj.covers z ⟨hz.1,h⟩ he
    exact ⟨Fin.castAdd m i,by rwa [Fin.append_left]⟩
  obtain ⟨i,hi⟩ := hk.covers z ⟨h,hz.2⟩ he
  exact ⟨Fin.natAdd n i,by rwa [Fin.append_right]⟩

theorem of_run (h : CentralRun S g a b U V n) (hs : SharpGap g) :
    ∃ J : Fin n → Jump, JumpCover S g a b J := by
  cases h with
  | one hj => exact one hj
  | two hj _ hk =>
    obtain ⟨J,hJ⟩ := one hj
    obtain ⟨K,hK⟩ := one hk
    exact ⟨Fin.append J K,hJ.append hK hs⟩

theorem exact_ties (h : JumpCover S g a b J) (z : ℝ) :
    (∃ i, (J i).x = z) ↔ z ∈ Ioo a b ∧ ¬ ∃! s, Minimum g z s := by
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨x,y,hx,hy,hj⟩ := h.actual i
    exact ⟨⟨hx.trans_lt hj.tie.inside.1,hj.tie.inside.2.trans_le hy⟩,hj.multiple⟩
  rintro ⟨hz,hz'⟩
  exact h.covers z ⟨hz.1.le,hz.2.le⟩ hz'

#print axioms of_run
#print axioms exact_ties
end JumpCover
end MainPaper.Cross
