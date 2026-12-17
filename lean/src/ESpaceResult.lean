import ESpaceChannel
import ESpaceScalar
import ESpaceUpper
import ESpaceRays

/-! Corollary E.1 on genuine adjacent group means, for the
consolidated paper. All comparison tests discharge within Lean. -/
noncomputable section
namespace AppendixE.Space
open AppendixA AppendixB AppendixD AppendixABCD Set MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1800000

variable {S T g : ℝ → ℝ} {m b p q r z w : ℝ} {k : ℕ}

theorem exclusion (hs : Response S g) : Exclusion S g := by
  intro m b p q r z w c
  have hl := (realized hs c).lower hs rfl
  have hu := c.upper hs
  have hq := c.cuts.2.2.2.1
  have hh := scalar c.gap.1 c.gap.2 hq.le c.ratio_lower c.ratio_upper
  exact (mul_lt_mul_of_pos_left hh (M_pos (c.right.seg.left.trans c.right.seg.right))).not_ge
    (hl.trans hu)

theorem on_ray (hs : Response S g) (h : Ray S g m p q z k)
    (hm : |m| < 3.50) (hp : m-p < 4.19) (hc : Spaced g) :
    ∃ j ≤ 2, Steps S g m p q z (k+j) :=
  all_pairs h hm hp hc (exclusion hs)

theorem verified (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566) :
    (∃ m, NearestZero (receiver S) m) ∧ ∃ T, RegularVersion S T (receiver S) ∧
      ∀ m, NearestZero (receiver S) m → Improved T (receiver S) m :=
  AppendixE.Space.original hs ho hb fun _ _ h _ => exclusion h

theorem of_feasible (hs : Measurable S) (ho : Minimizes S (receiver S))
    (ht : Measurable T) (hg : Measurable g)
    (hb : J T g ≤ ENNReal.ofReal 0.16692231009566) :
    (∃ m, NearestZero (receiver S) m) ∧ ∃ U, RegularVersion S U (receiver S) ∧
      ∀ m, NearestZero (receiver S) m → Improved U (receiver S) m :=
  AppendixE.Space.verified hs ho ((ho T g ht hg).trans hb)

/-- The same assertions hold for every almost-everywhere equal
representative that chooses a minimizing action everywhere. -/
theorem verified_any (hs : Measurable S) (ho : Minimizes S (receiver S))
    (hb : J S (receiver S) ≤ ENNReal.ofReal 0.16692231009566)
    (he : T =ᵐ[Bayes.source] S) (ht : ∀ x, Minimum (receiver S) x (T x))
    (hm : NearestZero (receiver S) m) :
    CentralBranches T (receiver S) m ∧ Improved T (receiver S) m := by
  have hb' := hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (by unfold Jfail; norm_num : 0 < Jfail)).mpr (by unfold Jfail; norm_num))
  obtain ⟨hc,hd⟩ := AppendixABCD.original_any hs ho hb' he ht hm
  have hg := (Bayes.fitted_source hs).regular
  have ht' : StrictMono T := fun x y h => action_order hg (ht x) (ht y) h
  have hh := Bayes.fit_congr ht'.monotone.measurable hs he
  have hr : Response T (receiver S) := response ht'.monotone.measurable (congrFun hh.symm) ht
  obtain ⟨hu,hu'⟩ := of_cost hs hb
  exact ⟨hc,combine hd (hm.small (location_of_cost hs hb').1 hg)
    hu hu' (exclusion hr) (exclusion hr.mirror)⟩

#print axioms exclusion
#print axioms on_ray
#print axioms verified
#print axioms of_feasible
#print axioms verified_any
end AppendixE.Space
