import Layout

namespace AppendixC.Source.Layout
open Grid Finset Split
variable {I : Type*} [DecidableEq I] {s : Finset I} {E : Finset (I × I)} {i j : I}
variable {v : I → V} {f g : ℕ → ℤ} {a b : V}

def Legal (v : I → V) (E : Finset (I × I)) :=
  ∀ z ∈ E, ok (v z.1) (mirror (v z.2))

theorem apart (e : ok a (mirror b)) : pos a + 288 ≤ pos b := by
  have h := (distance e).2
  unfold ok at e
  omega

theorem limits (path : Chain I s E i j) (e : Legal v E) :
    pos (v i) ≤ pos (v j) ∧ (∀ k ∈ s, pos (v k) ≤ pos (v j)) ∧
    (∀ k ∈ E, pos (v k.2) ≤ pos (v j)) := by
  induction path with
  | first i => simp
  | @step s E a i j _ _ _ ih =>
    obtain ⟨p,h,k⟩ := ih (fun z hz => e z (mem_insert_of_mem hz))
    have le : pos (v i) ≤ pos (v j) := (distance (e (i,j) (mem_insert_self _ _))).1.trans'
      (Nat.le_succ _)
    refine ⟨p.trans le,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact le_rfl
      · exact (h _ hu).trans le
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact le_rfl
      · exact (k _ hu).trans le

theorem extend (path : Chain I s E i j) (e : Legal v E) (hf : Matches v s E i f)
    (hg : ∀ u ≤ pos (v j), g u = f u) : Matches v s E i g := by
  obtain ⟨p,h,k⟩ := limits path e
  refine ⟨fun u hu => (hg u (hu.le.trans p)).trans (hf.1 u hu),
    fun x hx => (hg _ (h x hx)).trans (hf.2.1 x hx),?_⟩
  intro z hz u hl hr
  exact (hg _ (hr.le.trans (k z hz))).trans (hf.2.2 z hz u hl hr)

theorem partial_fill (path : Chain I s E i j) (e : Legal v E) :
    ∃ f, Matches v s E i f := by
  induction path with
  | first i =>
    refine ⟨fun u => if u < pos (v i) then wing (mirror (v i)) (pos (v i)-u) else site (v i),
      ?_⟩
    simp [Matches]; intro u hu h; omega
  | @step s E a i j prev _ _ ih =>
    have ep : Legal v E := fun z hz => e z (mem_insert_of_mem hz)
    obtain ⟨f,hf⟩ := ih ep
    let g := fun u => if u ≤ pos (v i) then f u else
      if u < pos (v j) then interior (v i) (v j) (u-pos (v i)) else site (v j)
    have he : pos (v i) < pos (v j) := (distance (e (i,j) (mem_insert_self _ _))).1
    have hg := extend (g:=g) prev ep hf (fun u hu => by simp [g,hu])
    refine ⟨g,hg.1,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · simp [g,not_le.mpr he]
      · exact hg.2.1 _ hk
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · intro u hl hr
        dsimp only at hl hr ⊢
        simp only [g,not_le.mpr hl,hr,↓reduceIte]
      · exact hg.2.2 k hk

theorem fill [Fintype I] (path : Chain I univ E i j) (e : Legal v E) :
    ∃ f, Fits v E i j f := by
  obtain ⟨f,hf⟩ := partial_fill path e
  refine ⟨fun u => if u ≤ pos (v j) then f u else wing (v j) (u-pos (v j)),
    extend path e hf (fun u hu => by simp [hu]), ?_⟩
  intro u hu _
  simp [not_le.mpr hu]

def loc (a : V) (u : ℕ) : ℤ :=
  if pos a ≤ u then nodeCap inputs a.1.val a.2.val (u-pos a)
  else nodeCap inputs (mirror a).1.val a.2.val (pos a-u)

def Near : Prop := ∀ (a : V) (u : ℕ), u ≤ 31 → nodeCap inputs a.1.val a.2.val u ≤ low
theorem high_loc (a : V) (u : ℕ) : loc a u ≤ high := by
  unfold loc; split <;> exact node_le_high _ _ _ _

theorem far [Grid.Receipts] (hn : Near) (a b : V) {x y : ℕ} (h : x+288 ≤ y) :
    nodeCap inputs a.1.val a.2.val x ≤ nodeCap inputs b.1.val b.2.val y := by
  by_cases hey : y ≤ 319
  · exact (hn _ _ (by omega)).trans ((source_shape Grid.Receipts.shape_check b.1 b.2).2.1 _ (by omega))
  · by_cases hy : y = 320
    · rw [hy, ← cap_lookup (source_row Grid.Receipts.shape_check b.1 b.2),
        (row_spec (source_row Grid.Receipts.shape_check b.1 b.2) 320 (by decide)).2.2.2.2.2.2 rfl]
      exact node_le_high _ _ _ _
    · conv_rhs => unfold nodeCap; rw [ite_eq_right (by omega)]
      exact node_le_high _ _ _ _

theorem to_left [Grid.Receipts] (hn : Near) (e : pos a+288 ≤ pos b) {u : ℕ} (hu : u ≤ pos a) :
    loc a u ≤ loc b u := by
  conv_rhs => unfold loc; rw [ite_eq_right (by omega)]
  unfold loc
  split
  · exact far hn a (mirror b) (by omega)
  · exact far hn (mirror a) (mirror b) (by omega)

theorem to_right [Grid.Receipts] (hn : Near) (e : pos a+288 ≤ pos b) {u : ℕ} (hu : pos b ≤ u) :
    loc b u ≤ loc a u := by
  unfold loc; rw [ite_eq_left hu, ite_eq_left (show pos a ≤ u by omega)]
  exact far hn b a (by omega)

theorem indoors (e : ok a (mirror b)) {u : ℕ} (hl : pos a < u) (hr : u < pos b) :
    interior a b (u-pos a) ≤ loc a u ∧ interior a b (u-pos a) ≤ loc b u := by
  have he := (distance e).2
  unfold interior gapPrice intervalPrice loc
  rw [ite_eq_left hl.le,ite_eq_right (not_le.mpr hr),
    show 4*sep a (mirror b)-(u-pos a) = pos b-u by omega]
  split <;> dsimp only [mirror] <;> omega

/-- For any source node through the final site, every individual site price
is an upper bound. A nearer site screens a remote site with no search. -/
theorem all_sites [Grid.Receipts] (hn : Near) (path : Chain I s E i j) (e : Legal v E)
    (hf : Matches v s E i f) {u : ℕ} (hu : u ≤ pos (v j)) :
    ∀ k ∈ s, f u ≤ loc (v k) u := by
  induction path with
  | first i =>
    intro x hx
    obtain rfl := mem_singleton.mp hx
    rcases hu.eq_or_lt with rfl|hu
    · rw [hf.2.1 _ (mem_singleton_self _)]
      simp [site,loc]
    · rw [hf.1 u hu,loc,ite_eq_right (not_le.mpr hu)]
      exact min_le_left _ _
  | @step s E a i j prev _ _ ih =>
    have ep : Legal v E := fun z hz => e z (mem_insert_of_mem hz)
    have fl : Matches v s E a f :=
      ⟨hf.1,fun k hk => hf.2.1 k (mem_insert_of_mem hk),fun z hz => hf.2.2 z (mem_insert_of_mem hz)⟩
    have he : ok (v i) (mirror (v j)) := e (i,j) (mem_insert_self _ _)
    have hj := apart he
    have hi : i ∈ s := by cases prev <;> simp
    have lower : ∀ k ∈ s, pos (v k) ≤ pos (v i) := (limits prev ep).2.1
    intro x hx
    by_cases hx' : u ≤ pos (v i)
    · have hh := ih ep fl hx'
      rcases mem_insert.mp hx with rfl|hx
      · exact (hh i hi).trans (to_left hn hj hx')
      · exact hh x hx
    rcases hu.eq_or_lt with rfl|hu
    · rw [hf.2.1 _ (mem_insert_self _ _)]
      have hg : site (v j) ≤ loc (v j) (pos (v j)) := by simp [site,loc]
      rcases mem_insert.mp hx with rfl|hx
      · exact hg
      · exact hg.trans (to_right hn (by have := lower x hx; omega) le_rfl)
    have hl := not_le.mp hx'
    have hh : f u = interior (v i) (v j) (u-pos (v i)) :=
      hf.2.2 (i,j) (mem_insert_self _ _) u hl hu
    rw [hh]
    obtain ⟨h1,h2⟩ := indoors he hl hu
    rcases mem_insert.mp hx with rfl|hx
    · exact h2
    have ord : x = i ∨ pos (v x)+288 ≤ pos (v i) := by
      clear ih fl hf hx' hl hh h1 h2
      induction prev with
      | first => exact Or.inl (mem_singleton.mp hx)
      | @step s0 e0 a0 i0 j0 pr _ _ _ =>
        rcases mem_insert.mp hx with rfl|hx
        · exact Or.inl rfl
        right
        have hl := (limits pr (v:=v) (fun z hz => ep z (mem_insert_of_mem hz))).2.1 x hx
        have hr : pos (v i0)+288 ≤ pos (v j0) := apart (ep (i0,j0) (mem_insert_self _ _))
        omega
    rcases ord with rfl|ord
    · exact h1
    · exact h1.trans (to_right hn ord hl.le)
end AppendixC.Source.Layout
