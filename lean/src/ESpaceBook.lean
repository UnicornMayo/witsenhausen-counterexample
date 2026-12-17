import VerifiedABCD

/-! Averaged site spacing for genuine consecutive risk centers, before
choosing an orientation. Both directions use the same comparison list. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixB AppendixC.Source AppendixD AppendixABCD Set
open scoped ENNReal
set_option maxHeartbeats 1600000

variable {S g : ℝ → ℝ} {x y u v : ℝ}

def Spaced (g : ℝ → ℝ) :=
  ∀ x y, Consecutive g x y → x ≤ 7.50 → -7.50 ≤ y →
    ∃ u v i j, Passing.Point x u i ∧ Passing.Point y v j ∧ 6.156 < v-u

theorem spaced (hg : Estimator g) (hb : restrictedValue g ≤ 0.16692231009566) :
    Spaced g := by
  rcases AppendixABC.alternatives hg with he|⟨n,Z,B,_,hz,hr,hc,hi⟩
  · linarith
  have hbudget := hi.trans hb
  obtain ⟨o,_,ho⟩ := hc.existsPass (hbudget.trans_lt (by norm_num))
  obtain ⟨m,hm⟩ := Passing.centers hg hz
  have hd := Passing.draw_all hm hr o ho
  obtain ⟨ha,hb'⟩ := Passing.endpoints hm hd
  intro x y hp hx hy
  obtain ⟨i,j,hij,rfl,rfl⟩ := hm.edge ha hb' x y hp hx hy
  have hl := Passing.point (hm.site i) (hd.near i)
  have hu := Passing.point (hm.site j) (hd.near j)
  refine ⟨_,_,_,_,hl,hu,?_⟩
  have he : (i,j) ∈ B.edges := by rw [hr.1]; exact OrderedList.mem_edges.mpr hij
  have hg' := hc.outer hbudget (i,j) he
  dsimp only at hg'
  rw [hr.2.1 i,hr.2.1 j] at hg'
  exact (hg' (le_trans hl.inward.2 (max_le hx (by norm_num)))
    (le_trans (le_min hy (by norm_num)) hu.inward.1)).1

theorem Spaced.mirror (h : Spaced g) (hg : Estimator g) : Spaced (reflect g) := by
  intro x y hp hx hy
  obtain ⟨u,v,i,j,hu,hv,hh⟩ := h _ _ (unmirror_pair hg hp) (by linarith) (by linarith)
  have hf := hu.flip
  have hk := hv.flip
  rw [neg_neg] at hf hk
  exact ⟨_,_,_,_,hk,hf,by linarith⟩

/-- Lower bound after undoing the inward shifts. -/
theorem Spaced.gap (h : Spaced g) (hp : Consecutive g x y)
    (hx : x ≤ 7.50) (hy : 0 ≤ y) :
    (x ≤ 0 → 6.156 < y-x) ∧ 6.156-7.50/76 < y-x := by
  obtain ⟨u,v,i,j,hu,hv,hh⟩ := h _ _ hp hx (by linarith)
  have hv' := (hv.pos hy).2.1
  have f (he : x ≤ 0) : 6.156 < y-x := by
    have hs := hu.inward
    rw [uIcc_of_le he] at hs
    linarith [hs.1]
  refine ⟨f,?_⟩
  rcases le_total x 0 with h0|h0
  · linarith [f h0]
  linarith [(hu.pos h0).2.2]

theorem of_cost (hs : Measurable S)
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566) :
    Spaced (receiver S) ∧ Spaced (reflect (receiver S)) := by
  have hg := (Bayes.fitted_source hs).regular
  have hi := finite_cost hs hg (hb.trans_lt ENNReal.ofReal_lt_top)
  unfold receiver at hb
  rw [evaluate hs hg.measurable (Filter.Eventually.of_forall fun _ => hg.int_risk _) hi] at hb
  have hu := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 0.16692231009566)).mp hb
  have hc := spaced hg ((sender_bound hg S hi).trans hu)
  exact ⟨hc,hc.mirror hg⟩

#print axioms spaced
#print axioms of_cost
#print axioms Spaced.gap
end AppendixE.Space
