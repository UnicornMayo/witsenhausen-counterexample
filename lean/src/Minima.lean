import Input
import GraphSound

/-!
The right endpoint is stored reflected. Thus a crossing (a,b) runs from
(a.pos-480) to (480-b.pos). The predicates refer to complete paths by means
of an actual witnessing end or edge, not just a numeric Bellman entry.
-/
namespace Grid
open OrderedPath
set_option maxHeartbeats 600000

def CompleteAt (d : Data) (c : Int) := Complete (graph d) (c+delta)
def Cross (d : Data) (a b : V) (c : Int) :=
  Through (graph d) (.crossing a (mirror b)) (c+delta)
def Span (d : Data) (c : Int) :=
  c+delta = empty ∨ (∃ a : V, a.1.val ≤ 630 ∧ Through (graph d) (.finish a) (c+delta)) ∨
    (∃ a : V, 330 ≤ a.1.val ∧ Through (graph d) (.start a) (c+delta))
def Across (d : Data) (kind : V → V → Prop) (c : Int) :=
  ∃ a b : V, tested a b ∧ kind a b ∧ (Cross d a b c ∨ Cross d b a c)
def Long (d : Data) := Across d (fun a b => 200 ≤ sep a b)
def Short (d : Data) := Across d (fun a b => sep a b < 200 ∧ ¬passes a b)
def Fail (d : Data) (c : Int) := Span d c ∨ Long d c ∨ Short d c
def Least (Q : Int → Prop) (m : Int) := Q m ∧ ∀ c, Q c → m ≤ c

variable {d : Data} {p : Rows} {a b : V} {c : Int}

theorem crossprice (d : Data) (p : Rows) (a b : V) :
    price (graph d) (pot p) mirror (.crossing a (mirror b)) =
    pot p a + gap d a b + pot p b := by
  simp only [price,graph,mirror_inv]

theorem cross_min (gd : Good d) (h : Grid.sweep d p = true)
    (e : ok a b) (v : pot p a + gap d a b + pot p b = c+delta) : Cross d a b c := by
  have w : Allowed (graph d) (.crossing a (mirror b)) := by
    change ok a (mirror (mirror b))
    rwa [mirror_inv]
  have Q := (witnessed_minimum (bellman gd h) (reflection h) _ w).1
  rw [crossprice, v] at Q
  exact Q

theorem cross_bound (gd : Good d) (h : Grid.sweep d p = true)
    (z : Cross d a b c) : target d p a b ≤ c+delta := by
  have e : (graph d).edge a (mirror b) := z.1
  have H := (witnessed_minimum (bellman gd h) (reflection h) (.crossing a (mirror b)) e).2 _ z
  rw [crossprice] at H
  change ok a (mirror (mirror b)) at e
  rw [mirror_inv] at e
  have := all_pairs gd h e
  omega

theorem need_bound (gd : Good d) (h : Grid.sweep d p = true)
    (z : Cross d a b c ∨ Cross d b a c) : need a b ≤ c+delta := by
  have ht : target d p a b ≤ c+delta := by
    rcases z with z|z
    · exact cross_bound gd h z
    · rw [target_symm]; exact cross_bound gd h z
  simp only [target, Int.max_le] at ht
  exact ht.2.1

/-- Four spacing targets in the index units used for the two windows. -/
def Thresholds (d : Data) := ∀ a b c, tested a b → (Cross d a b c ∨ Cross d b a c) →
    (a.1.val ≤ 575 → sep a b ≤ 126 → 167030*4000000000000 ≤ c) ∧
    (a.1.val ≤ 575 → sep a b = 127 → 166900*4000000000000 ≤ c) ∧
    (sep a b ≤ 123 → 166934*4000000000000 ≤ c) ∧
    (sep a b = 124 → 166850*4000000000000 ≤ c)

theorem thresholds (gd : Good d) (h : Grid.sweep d p = true) : Thresholds d := by
  intro a b c tst z
  have H := need_bound gd h z
  simp only [need, tst, ↓reduceIte, spacing, shortNet, longNet] at H
  split_ifs at H <;> omega

theorem exact_global (gd : Good d) (h : Grid.sweep d p = true) (w : holds d p = true) :
    Least (CompleteAt d) globalNet := by
  simp only [holds, decide_eq_true_eq] at w
  have hin : ∀ i, globalNet+delta ≤ pot p i + (graph d).right i :=
    fun i => (site h i).2.2.2.1
  have hv := optimum (graph d) (bellman gd h) (globalNet+delta) (by decide : globalNet+delta ≤ empty) hin
    (.inr ⟨(939,24), w.1.symm⟩)
  exact ⟨hv.1, fun c hc => by have := hv.2 _ hc; omega⟩

theorem exact_span (gd : Good d) (h : Grid.sweep d p = true) (w : holds d p = true) :
    Least (Span d) spanNet := by
  simp only [holds, decide_eq_true_eq] at w
  constructor
  · exact .inr (.inl ⟨(630,10), by decide, _, attained (bellman gd h) _, w.2.1.symm⟩)
  · rintro c (z|⟨a,ha,wa⟩|⟨a,ha,wa⟩)
    · have : spanNet+delta ≤ empty := by decide
      omega
    · have H := (witnessed_minimum (bellman gd h) (reflection h) (.finish a) trivial).2 _ wa
      have := (site h a).2.2.2.2 ha
      change pot p a + right d a ≤ c+delta at H
      omega
    · have H := (witnessed_minimum (bellman gd h) (reflection h) (.start a) trivial).2 _ wa
      have := (site h (mirror a)).2.2.2.2 (by simp only [mirror]; omega)
      change right d (mirror a) + pot p (mirror a) ≤ c+delta at H
      omega

theorem exact_long (gd : Good d) (h : Grid.sweep d p = true) (w : holds d p = true) :
    Least (Long d) longNet := by
  simp only [holds, decide_eq_true_eq] at w
  constructor
  · exact ⟨(630,10), (130,14), by decide, by decide,
      .inl (cross_min gd h (by decide) w.2.2.1)⟩
  · rintro c ⟨a,b,ht,hl,z⟩
    have H := need_bound gd h z
    simp only [need, ht, hl, ↓reduceIte] at H
    omega

theorem exact_short (gd : Good d) (h : Grid.sweep d p = true) (w : holds d p = true) :
    Least (Short d) shortNet := by
  simp only [holds, decide_eq_true_eq] at w
  constructor
  · exact ⟨(630,6), (179,2), by decide, by decide,
      .inl (cross_min gd h (by decide) w.2.2.2)⟩
  · rintro c ⟨a,b,ht,⟨hl,hf⟩,z⟩
    have H := need_bound gd h z
    simp only [need, ht, not_le.mpr hl, hf, ↓reduceIte] at H
    omega

structure Results (d : Data) (p : Rows) : Prop where
  prefixes : Bellman (graph d) (pot p)
  symmetry : Reflection (graph d) mirror
  all : Least (CompleteAt d) 666133533718879534
  span : Least (Span d) 670407590313799669
  long : Least (Long d) 669216139592311199
  short : Least (Short d) 668136159851715674
  failures : Least (Fail d) 668136159851715674
  spacing : Thresholds d

theorem sound_core (gd : Good d) (h : Grid.sweep d p = true) (w : holds d p = true) :
    Results d p := by
  have s := exact_span gd h w
  have l := exact_long gd h w
  have r := exact_short gd h w
  refine ⟨bellman gd h, reflection h, exact_global gd h w, s, l, r,
    ⟨.inr (.inr r.1), ?_⟩, thresholds gd h⟩
  rintro c (hs|hl|hr)
  · exact Int.le_trans (by decide : (668136159851715674:Int) ≤ spanNet) (s.2 _ hs)
  · exact Int.le_trans (by decide : (668136159851715674:Int) ≤ longNet) (l.2 _ hl)
  · exact r.2 _ hr

/-- A kernel theorem over arbitrary integer input and hint tables. -/
theorem sound {t p : Rows} (h : check t p = true) : Results (make t) p := by
  simp only [check, Bool.and_eq_true] at h
  exact sound_core (estimate_grid t) h.2 h.1
#print axioms sound
end Grid
