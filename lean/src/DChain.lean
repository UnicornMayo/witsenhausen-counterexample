import DGroup
import DForce

/-! The stopping rule is a finite induction. Its witness is a chain of
actual consecutive state intervals, with the test at each common switch. -/
noncomputable section
namespace AppendixD
open AppendixA Set
set_option maxHeartbeats 1800000
variable {S g : ℝ → ℝ} {y n L U V x s t z w : ℝ}

theorem forced_switch (hg : Estimator g) (hy : Accurate g y)
    (hs : Measurable S) (hm : ∀ x, Minimum g x (S x)) (ht : Force.Optimal S g)
    (hl : 7.50 ≤ y) (hu : y ≤ 25.22) (ha : y-L ≤ 4.35)
    (hb : ∀ x, x < L → S x ≤ y-4.75) :
    ∃ U s t, Departure g y U s t := by
  apply outward hg hy
  rintro ⟨s,he⟩
  refine Force.excluded hg hy hs hm ht hl hu ha hb ?_ ⟨s,he⟩
  intro x hx
  have hv := action_order hg (hm x) he.best hx.2
  exact (short_up hg hy hx.1.le (by linarith [hx.2]) (hm x)).resolve_right
    fun hh => by linarith [(abs_lt.mp he.near).2]

theorem Incoming.depart (h : Incoming S g y L) (hS : Response S g) (ht : Force.Optimal S g) :
    ∃ U s t, Departure g y U s t :=
  forced_switch hS.fit.regular h.acc hS.fit.measurable hS.best ht h.range.1.le h.range.2
    h.span.2 (h.bound hS.fit.regular)

/-- Quantities which the adjacent-group calculation in Appendix E uses. -/
structure Link (z x w : ℝ) : Prop where
  mean : -3.75 ≤ z ∧ z < 17
  spacing : 4.90 ≤ w-z ∧ w-z ≤ 8.50
  switch : -0.96 ≤ x ∧ x ≤ 21.81
  left : 1.90 ≤ x-z ∧ x-z ≤ 4.81
  right : 1.90 ≤ w-x ∧ w-x ≤ 4.81

structure Last (S g : ℝ → ℝ) (y U z : ℝ) : Prop where
  stop : z < 17 → ¬ ∃ n, Eligible g y n
  mean : 7.30 ≤ z ∧ z ≤ 26
  radius : 1.90 ≤ U-z ∧ U-z ≤ 4.81
  discarded : ∀ x, U < x → z+3.80 < S x
  failed : z < 17 → ∀ x, U < x → risk g (S x) < 0.17 →
    0.04 * (max 0 (7.93-(x-z)))^2 ≤ cost g x (S x)

theorem Exterior.last (h : Exterior S g y L U z) (hS : Response S g)
    (hd : Departure g y U s t) (hf : 4.03 < t-y)
    (hs : z < 17 → ¬ ∃ n, Eligible g y n) : Last S g y U z := by
  have hz := h.shift.2
  have hh := h.shift.1
  exact ⟨hs,⟨by linarith [h.range.1],by linarith [h.range.2]⟩,
    ⟨by linarith [h.radii.2.1],by linarith [h.radii.2.2]⟩,
    fun x hx => (hd.stop hf hz hs hx (hS.best x)).1,
    fun ht x hx => (hd.stop hf hz hs hx (hS.best x)).2 ht⟩

theorem Exterior.link (h : Exterior S g y L U z) (h' : Exterior S g n U V w)
    (hz : z < 17) (hl : 5.10 < n-y) (hu : n-y ≤ 8.06) : Link z U w := by
  obtain ⟨ha,hb⟩ := h.shift
  obtain ⟨hc,hd⟩ := h'.shift
  obtain ⟨he,hf⟩ := h.radii.2
  obtain ⟨hi,hj⟩ := h'.radii.1
  have hy := h.range.1
  constructor <;> constructor <;> linarith

/-- Number of additions is counted from the current exterior group.
Every constructor records its actual exit, including both minimizing
actions in the continuation case and the failed-step estimate at the end. -/
inductive Chain (S g : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℕ → Prop where
  | stop {y L U z s t : ℝ} (row : Exterior S g y L U z)
      (exit : Departure g y U s t) (far : 4.03 < t-y)
      (last : Last S g y U z) : Chain S g y L U z 0
  | append {y L U z s t n V w : ℝ} {k : ℕ} (row : Exterior S g y L U z)
      (exit : Departure g y U s t) (eligible : Eligible g y n)
      (tie : Tie g y n U s t) (step : 5.10 < t-y) (jump : 4.88 < t-s)
      (link : Link z U w) (rest : Chain S g n U V w k) :
      Chain S g y L U z (k+1)

theorem Chain.row {j : ℕ} (h : Chain S g y L U z j) : Exterior S g y L U z := by
  cases h <;> assumption

theorem Chain.terminal {j : ℕ} (h : Chain S g y L U z j) :
    ∃ n a b w, U ≤ b ∧ Exterior S g n a b w ∧ Last S g n b w := by
  induction h with
  | stop row _ _ last => exact ⟨_,_,_,_,le_rfl,row,last⟩
  | append _ _ _ _ _ _ _ rest ih =>
    obtain ⟨n,a,b,w,hl,he,ht⟩ := ih
    exact ⟨n,a,b,w,le_trans (rest.row.seg.left.trans rest.row.seg.right).le hl,he,ht⟩

theorem retain_aux (hS : Response S g) (ht : Force.Optimal S g) (k : ℕ)
    (h : Incoming S g y L) (hi : 17.160 ≤ y+5.10*(k:ℝ)) :
    ∃ U z j, j ≤ k ∧ Chain S g y L U z j := by
  induction k generalizing y L with
  | zero =>
    obtain ⟨U,s,t,hd⟩ := h.depart hS ht
    have he := h.exterior hS hd
    norm_num at hi
    have hn : groupMean S L U < 17 → ¬ ∃ n, Eligible g y n := by
      intro hz; exfalso; linarith [he.shift.1]
    have hf := (h.first hS hd).1
    exact ⟨U,_,0,le_rfl,.stop he hd hf (he.last hS hd hf hn)⟩
  | succ k ih =>
    obtain ⟨U,s,t,hd⟩ := h.depart hS ht
    have he := h.exterior hS hd
    by_cases hn : groupMean S L U < 17 ∧ ∃ n, Eligible g y n
    · obtain ⟨hz,n,hc⟩ := hn
      obtain ⟨hg,hj⟩ := h.second hS hd hc
      have hh := h.next hS hd hc hg hj (by linarith [he.shift.1])
      have hw : 5.10 < n-y := by
        have hq := hd.continues hc.2.2 hc.1 hc.2.1
        linarith [hc.2.2.ub hd.est hd.new hq.inside.2.le]
      push_cast at hi
      obtain ⟨V,w,j,hj',hr⟩ := ih hh (by linarith)
      exact ⟨U,_,j+1,Nat.succ_le_succ hj',.append he hd hc
        (hd.continues hc.2.2 hc.1 hc.2.1) hg hj (he.link hr.row hz hw hc.2.1) hr⟩
    have hf := (h.first hS hd).1
    exact ⟨U,_,0,Nat.zero_le _,.stop he hd hf
      (he.last hS hd hf (fun hz hn' => hn ⟨hz,hn'⟩))⟩

theorem retain (hS : Response S g) (ht : Force.Optimal S g) (h : Incoming S g y L) :
    ∃ U z j, j ≤ 2 ∧ Chain S g y L U z j := by
  apply retain_aux hS ht 2 h
  norm_num
  linarith [h.range.1]
#print axioms forced_switch
#print axioms retain
#print axioms Chain.terminal
end AppendixD
