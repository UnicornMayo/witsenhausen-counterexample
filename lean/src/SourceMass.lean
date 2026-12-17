import SourceShape

/-! The mass subtraction in the program counts exactly the open-gap
nodes. The same identity covers long edges and the reflected end. -/
namespace AppendixC.Source.Split
open Grid

lemma dataV (t : Rows) (v : V) : (make t).atV v = arm t v.1.val v.2.val :=
  data_arm t v.1 v.2

def globalMass (t : Rows) (u : ℕ) : ℤ := mu t ((u:ℤ) - 1920)
def totalMass (t : Rows) := ∑ u ∈ Finset.Ico 0 3841, globalMass t u

lemma fold_add (f : ℕ → ℤ) (w : ℕ) :
    ((List.range w).foldl (fun s j => s + f j) 0) = ∑ j ∈ Finset.range w, f j := by
  induction w with
  | zero => simp
  | succ w ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ]; simp [ih]

lemma mass_right (t : Rows) (i : ℕ) :
    massRight t i = ∑ u ∈ Finset.Ico (4*i+1) 3841, globalMass t u := by
  unfold massRight
  rw [fold_add (fun j => mu t (4 * center i + (j:ℤ) + 1)),Finset.sum_Ico_eq_sum_range,
    show 3841 - (4*i+1) = 3840 - 4*i by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold globalMass center
  congr 1
  omega

lemma mass_left (t : Rows) (j : ℕ) :
    massRight t j = ∑ u ∈ Finset.Ico 0 (3840-4*j), globalMass t u := by
  rw [mass_right]
  apply Finset.sum_bij (fun u _ => 3840-u)
  · intro u hu; simp only [Finset.mem_Ico] at *; omega
  · intro u hu v hv h; simp only [Finset.mem_Ico] at *; omega
  · intro u hu; refine ⟨3840-u,?_,?_⟩ <;> simp only [Finset.mem_Ico] at * <;> omega
  · intro u hu
    have hu' := (Finset.mem_Ico.mp hu).2
    have h : ((3840-u:ℕ):ℤ)-1920 = -((u:ℤ)-1920) := by omega
    unfold globalMass mu
    rw [h,Int.natAbs_neg]

lemma open_mass (t : Rows) {i j k : ℕ} (hs : i+j+k = 960) (hk : 1 ≤ k)
    (hT : totalMass t = total) :
    massRight t i + massRight t j - total =
      ∑ u ∈ Finset.Ico 1 (4*k), nodeMass t i u := by
  rw [mass_right t i,mass_left t j,← hT]
  let f := globalMass t
  have h1 : 4*i+1 ≤ 3840-4*j := by omega
  have h2 := Finset.sum_Ico_consecutive f h1 (show 3840-4*j ≤ 3841 by omega)
  have h3 := Finset.sum_Ico_consecutive f (Nat.zero_le (3840-4*j))
    (show 3840-4*j ≤ 3841 by omega)
  have h4 : (∑ u ∈ Finset.Ico 1 (4*k), nodeMass t i u) =
      ∑ x ∈ Finset.Ico (4*i+1) (3840-4*j), f x := by
    rw [show 3840-4*j = 4*k+4*i by omega,add_comm (4*i) 1,
        ← Finset.sum_Ico_add f 1 (4*k) (4*i)]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold nodeMass center f globalMass
    congr 1
    omega
  rw [h4]
  unfold totalMass
  unfold f at *
  linarith only [h2,h3]

def gapPrice (t : Rows) (i j n m k u : ℕ) : ℤ :=
  if k < 200 ∧ 18*((k:ℤ)+1) ≤ radius n+radius m+200 then
    min (nodeCap t i n u) (nodeCap t j m (4*k-u))
  else intervalPrice t i j n m k u

def openSource (t : Rows) (a b : V) : ℤ :=
  ∑ u ∈ Finset.Ico 1 (4*sep a b),
    gapPrice t a.1.val b.1.val a.2.val b.2.val (sep a b) u * nodeMass t a.1.val u

def binary (d : Data) (a b : V) : ℤ :=
  if 160 ≤ sep a b then 0 else
    credit (rates d a b).samples (d.atV a).w (d.atV b).w

lemma raw_source {t : Rows} (h : sourceOK (make t) = true)
    (hT : totalMass t = total) (a b : V) (hk : 72 ≤ sep a b) :
    raw (make t) a b = openSource t a b + binary (make t) a b := by
  obtain ⟨hx,hxo,_⟩ := source_shape h a.1 a.2
  obtain ⟨hy,hyo,_⟩ := source_shape h b.1 b.2
  have hs : a.1.val + b.1.val + sep a b = 960 := by unfold sep at *; omega
  have hm := open_mass t hs (show 1 ≤ sep a b by omega) hT
  unfold raw openSource
  by_cases hl : 200 ≤ sep a b
  · rw [ite_eq_left hl,binary,ite_eq_left (show 160 ≤ sep a b by omega),add_zero]
    unfold right empty
    simp only [data_mass, dataV, gapPrice, not_lt_of_ge hl, false_and, ite_false]
    rw [← low_sum t _ _ _ a.2 b.2 hs (Or.inr hl) hxo hyo,← hm]
    ring
  rw [ite_eq_right hl]
  change part (make t) a b + binary (make t) a b = _
  apply congrArg (· + binary (make t) a b)
  unfold part
  simp only [dataV,data_mass,hm]
  by_cases hg : 18*((sep a b:ℤ)+1) ≤ radius a.2.val+radius b.2.val+200
  · rw [high_arms t hk hs hg hx hy]
    simp only [gapPrice,lt_of_not_ge hl,hg,and_self,ite_true,
      cap_lookup (source_row h a.1 a.2),cap_lookup (source_row h b.1 b.2)]
  · rw [low_arms t _ _ _ a.2 b.2 hs (lt_of_not_ge hg) hxo hyo]
    simp only [gapPrice,hg,and_false,ite_false]

lemma reverse_source (t : Rows) (a b : V) (hk : 72 ≤ sep a b) :
    openSource t b a = openSource t a b := by
  have hs : a.1.val+b.1.val+sep a b = 960 := by unfold sep at *; omega
  have he : sep b a = sep a b := by unfold sep; rw [add_comm]
  unfold openSource
  rw [he,sum_reflect]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := (Finset.mem_Ico.mp hu).2.le
  rw [reflect_mass t hs hu']
  unfold gapPrice intervalPrice
  rw [Nat.sub_sub_self hu',add_comm (radius b.2.val),min_comm (nodeCap t b.1.val b.2.val _),
    add_comm (wingPrice (radius b.2.val) _)]

/-- Exact source component of every executable edge, including the branch
that canonicalizes by key, under the two finite table tests. -/
theorem gap_source {t : Rows} (h : sourceOK (make t) = true)
    (hT : totalMass t = total) (a b : V) (hk : 72 ≤ sep a b) :
    gap (make t) a b = openSource t a b +
      (if key a ≤ key b then binary (make t) a b else binary (make t) b a) := by
  unfold gap
  split
  · exact raw_source h hT a b hk
  · have hk' : 72 ≤ sep b a := by unfold sep at *; rwa [add_comm]
    rw [raw_source h hT b a hk',reverse_source t a b hk]

end AppendixC.Source.Split
