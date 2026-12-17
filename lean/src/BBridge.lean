import BGap
import BFamily
import SourceChain
import TiltRadius
import SourceEnvelope

/-! A true primitive term for each initial state, in exactly the
ordered-list notation of Appendix C. -/
noncomputable section
namespace AppendixB
open AppendixA AppendixC.Source AppendixC.Source.Book Set
set_option maxHeartbeats 1300000
variable {g : ℝ → ℝ} {s x : ℝ} {n : ℕ}
namespace Family

variable (Z : Family g (Fin (n+1))) (B : Book (Fin (n+1)))

def Realizes : Prop :=
  B.edges = OrderedList.edges n ∧
  (∀ i, (B.A i).site = Z.z i) ∧ (∀ i, B.trueMark i = Z.ξ i) ∧ (∀ i, (B.A i).mask = Z.A i)

theorem adjacent (hz : StrictMono Z.z) {i j : Fin (n+1)}
    (hi : Left Z.z x i) (hj : Right Z.z x j) : (i,j) ∈ OrderedList.edges n := by
  have hij : i < j := hz.lt_iff_lt.mp (hi.1.trans_lt hj.1)
  have h : i.val+1 = j.val := by
    by_contra hh
    let k : Fin (n+1) := ⟨i.val+1,by omega⟩
    have hik : i < k := by change i.val < i.val+1; omega
    have hkj : k < j := by change i.val+1 < j.val; omega
    rcases le_or_gt (Z.z k) x with hk|hk
    · exact (hz hik).not_ge (hi.2 _ hk)
    · exact (hz hkj).not_ge (hj.2 _ hk)
  exact OrderedList.mem_edges.mpr h

theorem realizes_radius (h : Z.Realizes B) (i : Fin (n+1)) : B.trueR i = Z.R i := by
  unfold trueR R reach intercept
  rw [h.2.2.1,h.2.2.2]

theorem true_term (hz : StrictMono Z.z) (h : Z.Realizes B) (hg : Estimator g)
    (hx : x ∈ Icc (-20:ℝ) 20) :
    ∃ f, B.TrueTerm 0 (Fin.last n) B.trueR f ∧ f x ≤ H g x := by
  obtain ⟨he,hl,hm,ha⟩ := h
  have hr := Z.realizes_radius B ⟨he,hl,hm,ha⟩
  rcases lt_or_ge (H g x) 0.48 with hc|hc
  swap
  · exact ⟨_,.cap,hc⟩
  rcases Z.bellman hg (abs_le.mpr hx) hc with ⟨i,_,hi⟩|⟨s,hs,hb⟩
  · rw [← ha,← hl,← hm] at hi
    rcases price_le_iff.mp hi with hd|⟨t,ht,hu,hp⟩
    · exact ⟨_,.site i,hd⟩
    · exact ⟨_,.marked i t ht hu,hp⟩
  rw [value_eq hs]
  by_cases h₁ : ∃ i, Z.z i ≤ x
  · obtain ⟨i,hi⟩ := left_exists h₁
    by_cases h₂ : ∃ j, x < Z.z j
    · obtain ⟨j,hj⟩ := right_exists h₂
      obtain ⟨hd,hc'⟩ := hb.gap hg hi hj
      have hed : (i,j) ∈ B.edges := he.symm ▸ Z.adjacent hz hi hj
      rw [← hr,← hr,← hl,← hl] at hd hc'
      exact ⟨_,.gap (i,j) hed hd,hc'⟩
    push Not at h₂
    have hlast : Left Z.z x (Fin.last n) :=
      ⟨h₂ _,fun j _ => hz.monotone (Fin.le_last j)⟩
    refine ⟨_,.right,?_⟩
    rw [hl,hr]
    exact hb.from_left hg hlast
  · push Not at h₁
    have hfirst : Right Z.z x 0 := ⟨h₁ _,fun j _ => hz.monotone (Fin.zero_le j)⟩
    refine ⟨_,.left,?_⟩
    rw [hl,hr]
    exact hb.from_right hg hfirst

theorem envelope_bound (hz : StrictMono Z.z) (h : Z.Realizes B) (hg : Estimator g)
    (hx : x ∈ Icc (-20:ℝ) 20) : B.envelope 0 (Fin.last n) B.trueR x ≤ H g x := by
  obtain ⟨f,hf,hx'⟩ := Z.true_term B hz h hg hx
  exact (B.envelope_le 0 (Fin.last n) B.trueR hf x).trans hx'

theorem spacing (hz : StrictMono Z.z) (i : Fin n) :
    3.60 < Z.z i.succ-Z.z i.castSucc := by
  have h : i.castSucc < i.succ := by change i.val < i.val+1; omega
  have hh := Z.apart _ _ h.ne'
  rw [abs_of_pos (sub_pos.mpr (hz h))] at hh
  linarith only [hh]

theorem spacing_type1 (hg : Estimator g) (hz : StrictMono Z.z) (i : Fin n)
    (h : Z.A i.castSucc = true ∨ Z.A i.succ = true) :
    4.20 < Z.z i.succ-Z.z i.castSucc := by
  have he : i.castSucc < i.succ := by change i.val < i.val+1; omega
  have hh := Z.apart_type1 hg he.ne' h.symm
  rw [abs_of_pos (sub_pos.mpr (hz he))] at hh
  linarith only [hh]
#print axioms true_term
#print axioms spacing_type1
#print axioms envelope_bound
end Family
end AppendixB
