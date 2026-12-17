import EThree
import EShort

/-! Conditional final comparison for a finite sequence. The only cost
input besides the feasible ceiling is the integrated local comparison.
Spacing, the gain from three pairs and the RMS bound are conclusions. -/
noncomputable section
namespace AppendixE
open Real Set
set_option maxHeartbeats 1500000
def Edge.debit (e : Edge) := if e.d ≤ 6.4 then 15/1000000 * Short.surv (e.z-4.4) else 0
def Edge.net (e : Edge) := e.penalty - e.debit
def Edge.cost (motion : Edge → ℝ) (e : Edge) := e.base + e.net + motion e

def Compared (J A : ℝ) (motion : Edge → ℝ) (edges : List Edge) :=
  0.16691 - 2*(1.46/1000000) + 0.65*A + total (Edge.cost motion) edges ≤ J

structure Stable (J A : ℝ) (motion : Edge → ℝ) (edges : List Edge) : Prop where
  spacing : ∀ e ∈ edges, 6.4 < e.d
  weight : 0.138 < total Edge.density edges
  joint : 0.65*A + total (fun e => e.square + motion e) edges ≤ J - 0.1669091
  lower : 0.1669091 ≤ J
  predictor : √A < 0.00451
  rms : √(total Edge.diff edges / total Edge.density edges) < 0.040

def Incident (z : ℝ) (l : List Edge) :=
  ∃ a t, l = a::t ∧ a.z = z ∧ a.d < 6.70 ∧ (z ≤ 0 → a.d ∈ Ioo 6.46 6.59)

variable {z J A : ℝ} {motion : Edge → ℝ} {l r : List Edge} {e : Edge}

theorem Within.excess (h : Within e) (hd : e.d ≤ 6.4) : allowance < e.net := by
  have ht := Short.penalty (z:=e.z) (d:=e.d) ⟨h.mean.1,h.short hd⟩ ⟨h.gap.1,hd⟩
  unfold Edge.net Edge.debit
  rw [ite_eq_left hd]
  have hu := h.penalty
  unfold Edge.square Edge.density at hu
  linarith only [hu,ht]

theorem Within.nonneg (h : Within e) : 0 ≤ e.net := by
  rcases le_or_gt e.d 6.4 with hd|hd
  · exact (by norm_num [allowance] : (0:ℝ) ≤ allowance).trans (h.excess hd).le
  unfold Edge.net Edge.debit
  rw [ite_eq_right hd.not_ge,sub_zero]
  exact e.square_nonneg.trans h.penalty

theorem Compared.long (hc : Compared J A motion l) (hu : J ≤ 0.16692231009566)
    (ha : 0 ≤ A) (hm : ∀ a ∈ l, 0 ≤ motion a) (hw : ∀ a ∈ l, Within a) : Long l := by
  have ht : total (Edge.cost motion) l < allowance := by
    unfold Compared at hc
    unfold allowance
    linarith only [hc,hu,ha]
  have hp : ∀ a ∈ l, 0 ≤ Edge.cost motion a :=
    fun a h => add_nonneg (add_nonneg (hw _ h).base (hw _ h).nonneg) (hm a h)
  intro a h
  have hn : a.net < allowance := by
    have hh := (le_total hp h).trans_lt ht
    unfold Edge.cost at hh
    linarith only [hh,(hw _ h).base,hm _ h]
  have hd : 6.4 < a.d := lt_of_not_ge fun he => hn.asymm ((hw _ h).excess he)
  unfold Edge.net Edge.debit at hn
  rw [ite_eq_right hd.not_ge,sub_zero] at hn
  exact ⟨hd,hn⟩

theorem cost_split (hw : ∀ a ∈ l, Within a) (hc : Long l) (f : Edge → ℝ) :
    total Edge.base l + total (fun e => e.square+f e) l ≤ total (Edge.cost f) l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hh,ht⟩ := List.forall_mem_cons.mp hw
    simp only [total_cons]
    have he : Edge.cost f a = a.base+a.penalty+f a := by
      unfold Edge.cost Edge.net Edge.debit
      rw [ite_eq_right hc.on_edge.1.not_ge,sub_zero]
    linarith only [ih ht hc.tail,he,hh.penalty]

theorem stable_of_joint (hu : J ≤ 0.16692231009566) (ha : 0 ≤ A)
    (hm : ∀ a ∈ l, 0 ≤ motion a) (hc : Long l)
    (hw : 0.138 < total Edge.density l)
    (hj : 0.65*A + total (fun e => e.square + motion e) l ≤ J-0.1669091) :
    Stable J A motion l := by
  have hs : total Edge.square l ≤ total (fun e => e.square + motion e) l :=
    total_mono fun a h => le_add_of_nonneg_right (hm a h)
  have hp : 0 ≤ total Edge.square l := total_nonneg fun a _ => a.square_nonneg
  refine ⟨fun a h => (hc a h).1,hw,hj,by linarith,?_,?_⟩
  · apply (Real.sqrt_lt ha (by norm_num)).mpr
    linarith
  have hw' : 0 < total Edge.density l := by linarith
  have hn : 0 ≤ total Edge.diff l := total_nonneg fun a _ =>
    mul_nonneg a.weight.le (sq_nonneg _)
  rw [Real.sqrt_lt (div_nonneg hn hw'.le) (by norm_num),div_lt_iff₀ hw']
  linarith only [total_diff l,hs,hw,hj,hu,ha]

/-- The numerical consequences of the integrated lower comparison on
the actual two rays. The starting mean may have either sign. -/
theorem stability (hl : Sequence z l) (hr : Sequence (-z) r) (hz : |z| ≤ 3.75)
    (hu : J ≤ 0.16692231009566) (ha : 0 ≤ A) (hm : ∀ a ∈ l++r, 0 ≤ motion a)
    (hc : Compared J A motion (l++r)) :
    Incident z l ∧ Incident (-z) r ∧ Stable J A motion (l++r) := by
  have hw : ∀ a ∈ l++r, Within a := by
    intro a h
    exact (List.mem_append.mp h).elim (hl.all a) (hr.all a)
  have hp := hc.long hu ha hm hw
  have h₁ : Long l := fun a h => hp a (List.mem_append.mpr (.inl h))
  have h₂ : Long r := fun a h => hp a (List.mem_append.mpr (.inr h))
  obtain ⟨hd,hg⟩ := recover hz hl hr h₁ h₂
  refine ⟨hl.first hz h₁,hr.first (by rwa [abs_neg]) h₂,stable_of_joint hu ha hm hp hd ?_⟩
  unfold Compared at hc
  linarith only [hc,hg,cost_split hw hp motion]

theorem Stable.switch {x y : ℝ} (h : Stable J A motion l)
    (hu : J ≤ 0.16692231009566) (ha : 0 ≤ A) (hm : ∀ a ∈ l, 0 ≤ motion a) (he : e ∈ l)
    (hg : 0.04*γ 7.70*(x-y)^2/2 ≤ motion e) : |x-y| < 0.165 := by
  have hp := le_total (f:=fun a => a.square+motion a)
    (fun a ha => add_nonneg a.square_nonneg (hm a ha)) he
  apply lt_of_not_ge
  intro ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.165) ht 2
  rw [sq_abs] at hs
  linarith only [hp,e.square_nonneg,h.joint,hu,ha,hg,
    mul_le_mul at_incident hs (by norm_num) (AppendixD.Force.gamma_pos _).le]

#print axioms stability
#print axioms Stable.switch
end AppendixE
