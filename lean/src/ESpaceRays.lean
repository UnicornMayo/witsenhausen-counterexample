import ESpaceViolation

/-! A chain contains a retained initial group, successive comparisons of
neighboring retained groups and the terminal comparison. The index
counts edges, not groups. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixB AppendixD AppendixABCD Set
open scoped ENNReal
set_option maxHeartbeats 2100000
variable {S g : ℝ → ℝ} {m b p q r s t z w : ℝ} {k j : ℕ}

inductive Steps (S g : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℕ → Prop where
  | stop {y L U z : ℝ} (row : Exterior S g y L U z)
      (last : Last S g y U z) : Steps S g y L U z 0
  | next {y L U z n V w : ℝ} {k : ℕ}
      (row : Retained S g y L U z) (edge : Bounds L U V z w)
      (rest : Steps S g n U V w k) : Steps S g y L U z (k+1)

theorem Steps.row (h : Steps S g m p q z k) : Retained S g m p q z := by
  cases h with
  | stop h _ => exact h.toRetained
  | next h _ _ => exact h

theorem append_all (hx : Exclusion S g) (h : Chain S g m p q z k) (hh : 2.30 ≤ z-p) :
    Steps S g m p q z k := by
  induction h with
  | stop row _ _ last => exact .stop row last
  | append row _ he ht _ hj hl rest ih =>
    have hb := next_pair hx row rest.row hh he ht hj hl
    exact .next row.toRetained hb (ih hb.next)

theorem starts (h : Ray S g m p q z k) : 2.38 < q-m ∧ q-m < 4.19 := by
  cases h with
  | one _ a _ _ _ => exact (first_radius a).1
  | two _ a _ _ _ _ _ _ => exact (first_radius a).1

theorem before_exterior (h : Ray S g m p q z k) (hm : |m| < 3.50)
    (hp : m-p < 4.19) (hs : Spaced g) :
    ∃ b r w, Bounds p q r z w ∧ Retained S g b q r w ∧
      (Exterior S g b q r w ∨ ∃ y u v, Bounds q r u w v ∧ Exterior S g y r u v) := by
  cases h with
  | one row hj hl tail _ =>
    obtain ⟨ha,hb⟩ := exterior_cap tail.row
    exact ⟨_,_,_,initial hs row hj hl (by linarith [tail.row.range.1])
      ha hp hb,tail.row.toRetained,.inl tail.row⟩
  | @two n r V W w v j row hj hl mid hn hnl tail _ =>
    obtain ⟨s,t,ht,_⟩ := hj.limits
    have hi := (first_radius hj).2
    have hu := (first_radius hn).1
    have h₁ := initial (r:=V) hs row hj hl (by linarith [ht.located.span.1,(abs_lt.mp hm).1])
      (lt_trans mid.shift (by norm_num)) hp (by linarith [(abs_lt.mp mid.shift).2,hu.1])
    obtain ⟨ha,hb⟩ := exterior_cap tail.row
    have h₂ := initial hs mid hn hnl (by linarith [tail.row.range.1]) ha hi.2 hb
    exact ⟨_,_,_,h₁,mid.toRetained,.inr ⟨_,_,_,h₂,tail.row⟩⟩

theorem all_pairs (h : Ray S g m p q z k) (hm : |m| < 3.50)
    (hp : m-p < 4.19) (hs : Spaced g) (hx : Exclusion S g) :
    ∃ j ≤ 2, Steps S g m p q z (k+j) := by
  cases h with
  | one row hj hl tail cap =>
    obtain ⟨ha,hb⟩ := exterior_cap tail.row
    have h₁ := initial hs row hj hl (by linarith [tail.row.range.1]) ha hp hb
    refine ⟨_,cap,?_⟩
    rw [Nat.add_comm]
    exact .next row.toRetained h₁ (append_all hx tail h₁.next)
  | @two n r V W w v j row hj hl mid hn hnl tail cap =>
    obtain ⟨s,t,ht,_⟩ := hj.limits
    have hi := (first_radius hj).2
    have hu := (first_radius hn).1
    have h₁ := initial (r:=V) hs row hj hl (by linarith [ht.located.span.1,(abs_lt.mp hm).1])
      (lt_trans mid.shift (by norm_num)) hp (by linarith [(abs_lt.mp mid.shift).2,hu.1])
    obtain ⟨ha,hb⟩ := exterior_cap tail.row
    have h₂ := initial hs mid hn hnl (by linarith [tail.row.range.1]) ha hi.2 hb
    refine ⟨_,cap,?_⟩
    rw [Nat.add_comm]
    exact .next row.toRetained h₁ (.next mid.toRetained h₂ (append_all hx tail h₂.next))

def Improved (S g : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ p q z k i j l, Interior S g m p q z ∧
    Ray S g m p q z k ∧ Ray (reflect S) (reflect g) (-m) (-q) (-p) (-z) i ∧
    (k+i+1=4 ∨ k+i+1=5) ∧ j ≤ 2 ∧ l ≤ 2 ∧ Steps S g m p q z (k+j) ∧
    Steps (reflect S) (reflect g) (-m) (-q) (-p) (-z) (i+l)

theorem combine (hr : Continued S g m) (hm : |m| < 3.50)
    (hs : Spaced g) (hs' : Spaced (reflect g))
    (hx : Exclusion S g) (hx' : Exclusion (reflect S) (reflect g)) :
    Improved S g m := by
  obtain ⟨p,q,z,k,i,hc,hr,hl,hi⟩ := hr
  obtain ⟨j,hj,hj'⟩ := all_pairs hr hm (by linarith [(starts hl).2]) hs hx
  obtain ⟨l,hℓ,hℓ'⟩ := all_pairs hl (by rwa [abs_neg]) (by linarith [(starts hr).2]) hs' hx'
  exact ⟨_,_,_,_,_,_,_,hc,hr,hl,hi,hj,hℓ,hj',hℓ'⟩

theorem original (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566)
    (hx : ∀ T h, Response T h → Force.Optimal T h → Exclusion T h) :
    (∃ m, NearestZero (receiver S) m) ∧ ∃ T, RegularVersion S T (receiver S) ∧
      ∀ m, NearestZero (receiver S) m → Improved T (receiver S) m := by
  have ht := hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (by unfold Jfail; norm_num : 0 < Jfail)).mpr (by unfold Jfail; norm_num))
  obtain ⟨h₁,T,hT⟩ := AppendixABCD.original hs ho ht
  have hv := hT.1.2.2.2.2
  obtain ⟨hu,hu'⟩ := of_cost hs hb
  exact ⟨h₁,T,hT,fun m hm => combine (hT.2 m hm).2
    (hm.small (location_of_cost hs ht).1 hv.2.fit.regular) hu hu'
    (hx _ _ hv.2 hv.1) (hx _ _ hv.2.mirror hv.1.mirror)⟩

#print axioms before_exterior
#print axioms combine
#print axioms original
end AppendixE.Space
