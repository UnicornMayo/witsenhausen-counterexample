import SourceNet

/-!
A finite common location draw. Insert 0 and 1 into the set of all
fractional coordinates. Each left endpoint has its cell length as
mass. Ties follow the manuscript's strict threshold convention.
-/
namespace AppendixC.Source
open Finset

noncomputable def width (t : Finset ℝ) (z : ℝ) : ℝ :=
  if h : (t.filter (z < ·)).Nonempty then (t.filter (z < ·)).min' h - z else 0

lemma width_nonneg (t : Finset ℝ) (z : ℝ) : 0 ≤ width t z := by
  unfold width
  split
  next h => exact sub_nonneg.mpr (mem_filter.mp (min'_mem _ h)).2.le
  exact le_rfl

lemma cdf_aux (t : Finset ℝ) (ht : 0 ∈ t) (ht0 : ∀ z ∈ t, 0 ≤ z)
    (s : Finset ℝ) :
    ∀ a ∈ t, s = t.filter (· < a) → ∑ z ∈ s, width t z = a := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro a ha he
    rw [sum_empty]
    apply le_antisymm (ht0 a ha)
    by_contra! h
    have hx : (0:ℝ) ∈ t.filter (· < a) := mem_filter.mpr ⟨ht,h⟩
    rw [← he] at hx
    exact notMem_empty _ hx
  | insert z s hz ih =>
    intro a ha he
    have hz0 : z ∈ t.filter (· < a) := he ▸ mem_insert_self z s
    obtain ⟨hzt,hza⟩ := mem_filter.mp hz0
    have hsm : s = t.filter (· < z) := by
      ext x
      constructor
      · intro hx
        have hxt : x ∈ t.filter (· < a) := he ▸ mem_insert_of_mem hx
        exact mem_filter.mpr ⟨(mem_filter.mp hxt).1, hz x hx⟩
      · intro hx
        obtain ⟨htx,hxz⟩ := mem_filter.mp hx
        have hxa : x ∈ t.filter (· < a) := mem_filter.mpr ⟨htx, hxz.trans hza⟩
        rw [← he] at hxa
        exact (mem_insert.mp hxa).resolve_left hxz.ne
    have hbig : a ∈ t.filter (z < ·) := mem_filter.mpr ⟨ha,hza⟩
    have hne : (t.filter (z < ·)).Nonempty := ⟨a,hbig⟩
    have hmin : (t.filter (z < ·)).min' hne = a := by
      apply le_antisymm (min'_le _ a hbig)
      by_contra! hh
      obtain ⟨hm,hzm⟩ := mem_filter.mp (min'_mem _ hne)
      have hsm' : (t.filter (z < ·)).min' hne ∈ t.filter (· < a) :=
        mem_filter.mpr ⟨hm,hh⟩
      rw [← he] at hsm'
      exact (hz _ ((mem_insert.mp hsm').resolve_left hzm.ne')).not_ge hzm.le
    have hn : z ∉ s := fun h => lt_irrefl z (hz z h)
    rw [sum_insert hn, ih z hzt hsm, width, dite_eq_left hne, hmin]
    ring

structure Cuts where
  nodes : Finset ℝ
  bot : 0 ∈ nodes
  top : 1 ∈ nodes
  lo : ∀ z ∈ nodes, 0 ≤ z
  hi : ∀ z ∈ nodes, z ≤ 1

noncomputable def Cuts.law (t : Cuts) : Law {z // z ∈ t.nodes} where
  w z := width t.nodes z
  nonneg z := width_nonneg _ _
  total := by
    rw [← sum_subtype t.nodes (fun _ => Iff.rfl) (width t.nodes)]
    have hc := cdf_aux t.nodes t.bot t.lo (t.nodes.filter (· < 1)) 1 t.top rfl
    rw [sum_filter] at hc
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro z hz
    split
    · rfl
    next hn =>
      have h : ¬ (t.nodes.filter (z < ·)).Nonempty := by
        rintro ⟨x,hx⟩
        obtain ⟨hm,hzx⟩ := mem_filter.mp hx
        exact hn (hzx.trans_le (t.hi x hm))
      exact dite_eq_right h

lemma Cuts.cdf (t : Cuts) {a : ℝ} (ha : a ∈ t.nodes) :
    t.law.avg (fun z => if (z : ℝ) < a then 1 else 0) = a := by
  unfold Law.avg
  simp only [Cuts.law,mul_ite,mul_one,mul_zero]
  rw [← sum_subtype t.nodes (fun _ => Iff.rfl)
    (fun z => if z < a then width t.nodes z else 0), ← sum_filter]
  exact cdf_aux _ t.bot t.lo _ a ha rfl

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

noncomputable def allCuts (a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) : Cuts where
  nodes := insert 0 (insert 1 (univ.image a))
  bot := by simp
  top := by simp
  lo := by
    intro z hz
    simp only [mem_insert,mem_image] at hz
    rcases hz with rfl|rfl|⟨i,_,rfl⟩
    · exact le_rfl
    · norm_num
    · exact (ha i).1
  hi := by
    intro z hz
    simp only [mem_insert,mem_image] at hz
    rcases hz with rfl|rfl|⟨i,_,rfl⟩
    · norm_num
    · exact le_rfl
    · exact (ha i).2

theorem common_draw (a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∃ t : Cuts, ∀ i, t.law.avg (fun z => if (z : ℝ) < a i then 1 else 0) = a i := by
  refine ⟨allCuts a ha, fun i => Cuts.cdf _ ?_⟩
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem a (mem_univ i)))

noncomputable def rounded (m : ℤ) (a z : ℝ) : ℤ := m + if z < a then 1 else 0

/-- Any two gap draws differ by at most one, including ties. -/
theorem adjacent (m n : ℤ) (a b z w : ℝ) :
    rounded n b z - rounded m a z ≤ rounded n b w - rounded m a w + 1 := by
  unfold rounded
  split_ifs <;> first | omega | linarith

lemma rounded_mean (p : Law Ω) {z : Ω → ℝ} (m : ℤ) {a : ℝ}
    (ha : p.avg (fun i => if z i < a then 1 else 0) = a) :
    p.avg (fun i => (rounded m a (z i) : ℝ)) = (m : ℝ) + a := by
  simpa [rounded,ha] using p.affine (m:ℝ) 1 (fun i => if z i < a then 1 else 0)

lemma gap_mean (p : Law Ω) {z : Ω → ℝ} (m n : ℤ) {a b : ℝ}
    (ha : p.avg (fun i => if z i < a then 1 else 0) = a)
    (hb : p.avg (fun i => if z i < b then 1 else 0) = b) :
    p.avg (fun i => ((rounded n b (z i) - rounded m a (z i) : ℤ) : ℝ)) =
      20 * ((((n:ℝ)+b)/20) - (((m:ℝ)+a)/20)) := by
  simp only [Int.cast_sub,Law.avg,mul_sub,Finset.sum_sub_distrib]
  have h1 := rounded_mean p m ha
  have h2 := rounded_mean p n hb
  unfold Law.avg at h1 h2
  linarith only [h1,h2]

/-- Gap lower bounds from mean preservation and the common draw. -/
lemma admissible (p : Law Ω) {gap : Ω → ℤ} {d : ℝ} {k : ℤ}
    (hmean : p.avg (fun i => (gap i : ℝ)) = 20*d)
    (hadj : ∀ i j, gap i ≤ gap j + 1) (hd : (k : ℝ) / 20 < d) :
    ∀ i, k ≤ gap i := by
  intro i
  by_contra! hi
  have h := p.mono (f:=fun o => (gap o : ℝ)) (g:=fun _ => (k:ℝ)) fun o => by
    have : gap o ≤ k := by have := hadj o i; omega
    exact_mod_cast this
  rw [hmean] at h
  simp only [Law.avg,← Finset.sum_mul,p.total,one_mul] at h
  linarith

lemma location_error (p : Law Ω) {z : Ω → ℝ} (m : ℤ) {a : ℝ}
    (ha : p.avg (fun i => if z i < a then 1 else 0) = a) :
    Cell p (1/20) (fun i => (rounded m a (z i) : ℝ)/20 - ((m:ℝ)+a)/20) := by
  constructor
  · have he := p.affine (-((m:ℝ)+a)/20) (1/20) (fun i => (rounded m a (z i) : ℝ))
    rw [rounded_mean p m ha] at he
    convert he using 1
    · congr 1
      funext i; ring
    · ring
  · refine ⟨-a/20, (1-a)/20, by linarith, by linarith, fun i _ => ?_⟩
    simp only [rounded]
    split <;> push_cast <;> constructor <;> linarith

lemma Cell.neg {p : Law Ω} {h : ℝ} {e : Ω → ℝ} (he : Cell p h e) :
    Cell p h (fun i => -e i) := by
  obtain ⟨hz,l,r,hlr,hw,hr⟩ := he
  refine ⟨?_, -r, -l, by linarith, by linarith, ?_⟩
  · simpa [Law.avg,← Finset.sum_neg_distrib] using congrArg Neg.neg hz
  · intro i hi
    exact ⟨neg_le_neg (hr i hi).2,neg_le_neg (hr i hi).1⟩

end AppendixC.Source
