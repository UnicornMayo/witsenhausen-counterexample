import DPassing

/-! Ordered comparison sites recover all risk centers between the first and last
listed centers, even when a center lies outside the site cutoff. -/
noncomputable section
namespace AppendixD.Passing
open AppendixA AppendixB Set

variable {g : ℝ → ℝ} {n : ℕ} {Z : Family g (Fin (n+1))}

private theorem site_strict {x y u v a b : ℝ} {A B : Bool} (hg : Estimator g)
    (hx : Site g x A u a) (hy : Site g y B v b) (h : x < y) : u < v := by
  have hsep := center_spacing hg hx.1 hy.1 (center_level hx) (center_level hy) h.ne
  rw [abs_of_neg (sub_neg.mpr h)] at hsep
  linarith only [hsep, (abs_lt.mp hx.displacement).1, (abs_lt.mp hy.displacement).2]

theorem site_order {x y u v a b : ℝ} {A B : Bool} (hg : Estimator g)
    (hx : Site g x A u a) (hy : Site g y B v b) : u < v ↔ x < y := by
  refine ⟨fun huv => ?_,site_strict hg hx hy⟩
  rcases lt_trichotomy x y with h|rfl|h
  · exact h
  · exact (huv.ne (unique_site hx hy).1).elim
  · exact (huv.asymm (site_strict hg hy hx h)).elim

private theorem recover {m : Fin (n+1) → ℝ} (hg : Estimator g)
    (hs : ∀ i, Site g (m i) (Z.A i) (Z.z i) (Z.ξ i)) (x : ℝ) (hx : Center g x)
    (hb : ∀ {A w r}, Site g x A w r → |w| ≤ 24) : ∃ i, m i = x := by
  obtain ⟨A,w,r,hw,hi⟩ := Z.covers x (center_local hg hx) hx.1
  obtain ⟨i,hi⟩ := hi (hb hw)
  refine ⟨i,le_antisymm ?_ ?_⟩
  · exact le_of_not_gt (fun h => hi.not_gt ((site_order hg hw (hs i)).mpr h))
  · exact le_of_not_gt (fun h => hi.not_lt ((site_order hg (hs i) hw).mpr h))

theorem centers (hg : Estimator g) (hz : StrictMono Z.z) : ∃ m, Centers Z m := by
  choose m hs using Z.actual
  have hc : ∀ i, Center g (m i) := fun i => (site_iff_center hg).mp ⟨_,_,_,hs i⟩
  have hm : StrictMono m := fun i j hij => (site_order hg (hs i) (hs j)).mp (hz hij)
  have complete : ∀ x, Center g x → m 0 ≤ x → x ≤ m (Fin.last n) → ∃ i, m i = x := by
    intro x hx hl hr
    apply recover hg hs x hx
    intro A w r hw
    have hw0 : Z.z 0 ≤ w := le_of_not_gt fun h => hl.not_gt ((site_order hg hw (hs 0)).mp h)
    have hwn : w ≤ Z.z (Fin.last n) :=
      le_of_not_gt fun h => hr.not_gt ((site_order hg (hs (Fin.last n)) hw).mp h)
    exact abs_le.mpr ⟨(abs_le.mp (Z.kept 0)).1.trans hw0,
      hwn.trans (abs_le.mp (Z.kept (Fin.last n))).2⟩
  refine ⟨m,hs,hc,hm,?_,?_,?_,?_⟩
  · intro x hx hb
    apply recover hg hs x hx
    intro A w r hw
    rw [abs_le] at hb ⊢
    have hd := abs_lt.mp hw.displacement
    constructor <;> linarith
  · intro h
    rcases mem_uIcc.mp (hs 0).shift.1 with h0|h0
    · exact h0.1.trans_lt h
    · linarith only [h,h0.1]
  · intro h
    rcases mem_uIcc.mp (hs (Fin.last n)).shift.1 with h0|h0
    · linarith only [h,h0.2]
    · exact h.trans_le h0.2
  intro hl hr x y h hx hy
  have hx0 : m 0 ≤ x := le_of_not_gt fun h' =>
    h.empty _ ⟨h',hl.trans_le hy⟩ (hc 0)
  have hyn : y ≤ m (Fin.last n) := le_of_not_gt fun h' =>
    h.empty _ ⟨hx.trans_lt hr,h'⟩ (hc (Fin.last n))
  obtain ⟨i, rfl⟩ := complete x h.left hx0 (h.ordered.le.trans hyn)
  obtain ⟨j, rfl⟩ := complete y h.right (hx0.trans h.ordered.le) hyn
  refine ⟨i,j,?_,rfl,rfl⟩
  have hij : i < j := hm.lt_iff_lt.mp h.ordered
  by_contra hh
  let k : Fin (n+1) := ⟨i.val+1,by omega⟩
  have hik : i < k := by change i.val < i.val+1; omega
  have hkj : k < j := by change i.val+1 < j.val; omega
  exact h.empty _ ⟨hm hik,hm hkj⟩ (hc k)

#print axioms centers
end AppendixD.Passing
