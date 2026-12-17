import TiltBridge
import TiltTable
import LatticeGrid

/-!
# The rounded binary credit in the executable Appendix C graph
-/

namespace Grid
set_option maxRecDepth 5000 in
lemma normalized_eq_weight (t : Rows) (a : V) :
    normalized (make t) a = (weight t a.1.val a.2.val:ℝ)/scale := by
  simp only [normalized, Data.atV, make, Array.getElem?_ofFn, a.1.isLt, a.2.isLt,
    ↓reduceDIte, Option.getD_some]
  rfl
end Grid

namespace AppendixC.Source
open Finset Real Grid
noncomputable section

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

/-- A genuine vertex, at a rounded location. Right endpoints are then
reflected by Grid.mirror. -/
def GridSite.v (A : GridSite) (m : Mark) (z : ℝ) (hz : 0 ≤ z) : V :=
  (⟨(A.draw z + 480).toNat, by
    have h := abs_le.mp (A.bounded hz)
    omega⟩, m)

theorem GridSite.v_center (A : GridSite) (m : Mark) (z : ℝ) (hz : 0 ≤ z) :
    center (A.v m z hz).1.val = A.draw z := by
  have h := abs_le.mp (A.bounded hz)
  simp only [GridSite.v, center]
  omega

theorem GridSite.sep_eq (A B : GridSite) (u v : Mark) (z : ℝ) (hz : 0 ≤ z)
    (hg : 0 ≤ B.draw z - A.draw z) :
    (sep (A.v u z hz) (mirror (B.v v z hz)) : ℤ) = B.draw z - A.draw z := by
  have h := abs_le.mp (A.bounded hz)
  have h' := abs_le.mp (B.bounded hz)
  simp only [GridSite.v, sep, mirror]
  omega

theorem normalized_mirror (t : Rows) (v : V) :
    normalized (make t) (mirror v) = normalized (make t) v := by
  have h : center (mirror v).1.val = -center v.1.val := by
    simp only [mirror, center]
    omega
  rw [normalized_eq_weight, normalized_eq_weight]
  simp only [weight, h, Int.natAbs_neg]
  rfl

def GridSite.lookup (A : GridSite) (t : Rows) (m : J → Mark) (z : Ω → ℝ) (j : J) (i : Ω) :=
  (col t (m j).val (A.draw (z i)).natAbs : ℝ) / Grid.scale

omit [Fintype Ω] [Fintype J] in
theorem GridSite.lookup_v (A : GridSite) (t : Rows) (m : J → Mark)
    (z : Ω → ℝ) (hz : ∀ i, 0 ≤ z i) (j : J) (i : Ω) :
    normalized (make t) (A.v (m j) (z i) (hz i)) = A.lookup t m z j i := by
  rw [normalized_eq_weight]
  unfold weight
  rw [A.v_center]
  rfl

omit [Fintype Ω] [Fintype J] in
theorem GridSite.lookup_ratio (A : GridSite) {t : Rows} (ht : adjacentCheck t = true)
    (m : J → Mark) {z : Ω → ℝ} (hz : ∀ i, 0 ≤ z i) (j : J) (i k : Ω) :
    0 < A.lookup t m z j i ∧ A.lookup t m z j i ≤ A.lookup t m z j k * (1+1/20) := by
  have h := abs_le.mp (A.adjacent (z i) (z k))
  obtain ⟨ha, hb⟩ := adjacent_col ht (m j)
    (abs_le.mp (A.bounded (hz i))) (abs_le.mp (A.bounded (hz k))) (by omega)
  unfold GridSite.lookup
  refine ⟨div_pos (Int.cast_pos.mpr ha) scale_pos, ?_⟩
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  have hh : 20*(col t (m j).val (A.draw (z i)).natAbs : ℝ) ≤
      21*(col t (m j).val (A.draw (z k)).natAbs : ℝ) := by exact_mod_cast hb
  linarith only [hh]

def GridSite.tableEndpoint (A : GridSite) (p : Law Ω) (q : Law J) {gap : Ω → ℤ} {d : ℝ}
    (hmean : p.avg (fun i => (gap i : ℝ)) = 20*d)
    (hadj : ∀ i j, gap i ≤ gap j + 1) {t : Rows} (ht : adjacentCheck t = true)
    (m : J → Mark) {z : Ω → ℝ} (hz : ∀ i, 0 ≤ z i) :
    Tilt.Endpoint (p.gapDraw hmean hadj) q.toTilt where
  w := A.lookup t m z
  l j := (univ.image (A.lookup t m z j)).min' (p.nonempty.image _)
  pos := by
    intro j _
    obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem _ (p.nonempty.image (A.lookup t m z j)))
    exact hi ▸ (A.lookup_ratio ht m hz j i i).1
  bounds := by
    intro j _ i _
    refine ⟨min'_le _ _ (mem_image_of_mem _ (mem_univ i)), ?_⟩
    obtain ⟨k, _, hk⟩ := mem_image.mp (min'_mem _ (p.nonempty.image (A.lookup t m z j)))
    rw [← hk]
    exact (A.lookup_ratio ht m hz j i k).2

/-- Common threshold means hold under the finite law constructed in SourceDraw. -/
def GridSite.centered (A : GridSite) (p : Law Ω) (z : Ω → ℝ) :=
  p.avg (fun i => if z i < A.a then 1 else 0) = A.a

theorem GridSite.gap_mean (A B : GridSite) {p : Law Ω} {z : Ω → ℝ}
    (ha : A.centered p z) (hb : B.centered p z) :
    p.avg (fun i => ((B.draw (z i) - A.draw (z i) : ℤ) : ℝ)) = 20 * (B.site - A.site) :=
  Source.gap_mean p A.n B.n ha hb

omit [Fintype Ω] in
theorem GridSite.gap_adj (A B : GridSite) (z : Ω → ℝ) (i j : Ω) :
    B.draw (z i) - A.draw (z i) ≤ B.draw (z j) - A.draw (z j) + 1 :=
  Source.adjacent A.n B.n A.a B.a (z i) (z j)

/-- Actual graph admissibility for one pair. -/
theorem GridSite.allowed (A B : GridSite) {p : Law Ω} {z : Ω → ℝ}
    (ha : A.centered p z) (hb : B.centered p z) (hz : ∀ i, 0 ≤ z i)
    (u v : Mark) (hu : decide (u.val < 25) = A.mask) (hv : decide (v.val < 25) = B.mask)
    (hd : 3.60 < B.site - A.site)
    (hA : A.mask = true ∨ B.mask = true → 4.20 < B.site - A.site) (i : Ω) :
    ok (A.v u (z i) (hz i)) (mirror (B.v v (z i) (hz i))) := by
  have hg := A.gap_mean B ha hb
  have h₁ := admissible p hg (A.gap_adj B z) (k := 72) (by norm_num; linarith) i
  have he := A.sep_eq B u v (z i) (hz i) (by omega)
  by_cases hw : A.mask = true ∨ B.mask = true
  · have h₂ := admissible p hg (A.gap_adj B z) (k := 84) (by norm_num; linarith [hA hw]) i
    exact Or.inl (by omega)
  · have hh : ¬ (u.val < 25 ∨ v.val < 25) := by simpa [← hu, ← hv] using hw
    refine Or.inr ⟨by omega, ?_, ?_⟩
    · change 25 ≤ u.val; omega
    · change 25 ≤ v.val; omega

def GridSite.expected (A : GridSite) (t : Rows) (p : Law Ω) (q : Law J)
    (z : Ω → ℝ) (u : J → Mark) :=
  (p.pair q).avg (fun o => A.lookup t u z o.2 o.1)

def GridSite.meshPrice (A B : GridSite) (t : Rows) {z : Ω → ℝ}
    (hz : ∀ i, 0 ≤ z i) (u v : J → Mark) (o : Ω × J) :=
  gapBinary (make t) (A.v (u o.2) (z o.1) (hz o.1)) (mirror (B.v (v o.2) (z o.1) (hz o.1)))

/-- Exact signed-integer graph price, compared with the undamped, normalized
Gaussian integral. This uses the common location threshold and any independent
joint law for the two endpoint marks. -/
theorem GridSite.mesh_transfer (A B : GridSite) {p : Law Ω} (q : Law J)
    {z : Ω → ℝ} (ha : A.centered p z) (hb : B.centered p z) (hz : ∀ i, 0 ≤ z i)
    {t : Rows} (ht : ValidSamples t) (hw : adjacentCheck t = true)
    (u v : J → Mark) (hu : ∀ j, decide ((u j).val < 25) = A.mask)
    (hv : ∀ j, decide ((v j).val < 25) = B.mask) (hd : 3.60 < B.site - A.site) :
    (p.pair q).avg (fun o => (A.meshPrice B t hz u v o : ℝ)/(S:ℝ)^2) ≤
      Tilt.credit A.mask B.mask (B.site - A.site)
        (A.expected t p q z u) (B.expected t p q z v) (fun _ => 0) / √(2*π) := by
  let d := B.site - A.site
  have hg := A.gap_mean B ha hb
  have hj := A.gap_adj B z
  let W := A.tableEndpoint p q hg hj hw u hz
  let V := B.tableEndpoint p q hg hj hw v hz
  let L := fun j i => A.v (u j) (z i) (hz i)
  let H := fun j i => mirror (B.v (v j) (z i) (hz i))
  have h := transfer_binary ht A.mask B.mask W V L H (by linarith : 1/10 < B.site - A.site)
    (by
      intro j _ i _
      have h₁ := admissible p hg hj (k := 72) (by norm_num; linarith) i
      have he := A.sep_eq B (u j) (v j) (z i) (hz i) (by omega)
      refine ⟨by dsimp only [L,H]; omega, ?_, hu j, hv j, A.lookup_v t u z hz j i, ?_⟩
      · have hh : (sep (L j i) (H j i) : ℝ) =
            ((B.draw (z i) - A.draw (z i) : ℤ) : ℝ) := by exact_mod_cast he
        change (sep (L j i) (H j i) : ℝ) / 20 = d + (_ / 20 - d)
        rw [hh]
        ring
      · rw [show H j i = mirror (B.v (v j) (z i) (hz i)) by rfl, normalized_mirror]
        exact B.lookup_v t v z hz j i)
  rw [Law.gap_avg, Law.gap_avg, Law.gap_avg] at h
  have h₀ : (p.pair q).avg (fun o => (A.meshPrice B t hz u v o : ℝ)) ≤
      Tilt.credit A.mask B.mask (B.site - A.site)
        (A.expected t p q z u) (B.expected t p q z v) (fun _ => 0) *
        (Grid.scale^2 / √(2*π)) := h
  have hs : (S:ℝ) = Grid.scale := by norm_num [S, Grid.scale]
  simp only [hs, Law.avg, ← mul_div_assoc, ← sum_div]
  rw [div_le_iff₀ (pow_pos scale_pos 2)]
  unfold Law.avg at h₀
  exact h₀.trans_eq (by ring)

end
end AppendixC.Source

