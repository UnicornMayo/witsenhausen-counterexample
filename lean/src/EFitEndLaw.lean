import EFitEnds
import EEndBinary

/-! Normalization and translation for the actual terminal group. -/
noncomputable section
namespace AppendixE.Fit
open Real Set MeasureTheory AppendixA AppendixD AppendixD.Bayes AppendixD.Overlap
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {S g : ℝ → ℝ} {y p q z : ℝ}

theorem mono_response (hs : Response S g) : Monotone S :=
  (show StrictMono S from fun x y h => action_order hs.fit.regular (hs.best x) (hs.best y) h).monotone

theorem region_eq (hp : p < q) (f : ℝ → ℝ) :
    (∫ x, f x ∂region p q) = mass p q*(∫ x, f x ∂group p q) := by
  rw [scaled hp,region,restrict_eq hp]

theorem region_mass (hp : p < q) : (region p q).real univ = mass p q := by
  let _ := group_prob hp
  simpa only [integral_const,probReal_univ,smul_eq_mul,mul_one] using
    region_eq hp (fun _ => 1)

theorem source_ae : source ≪ volume :=
  ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num)

def relative (S : ℝ → ℝ) (z x : ℝ) := S x-z

theorem centered_end (hs : Response S g) (hr : Retained S g y p q z) :
    End.Centered (region p q) (relative S z) 0.375 0.0107 := by
  have hp := hr.seg.left.trans hr.seg.right
  have hS := hs.fit.measurable
  let _ := group_prob hp
  refine ⟨region_pos hp,hS.sub_const _,by norm_num,by norm_num,?_,?_,?_⟩
  · apply (ae_restrict_iff' measurableSet_Icc).mpr
    have hc : Ioo p q =ᵐ[source] Icc p q := source_ae.ae_le Ioo_ae_eq_Icc
    filter_upwards [hc] with x hx
    intro h
    have hi : x ∈ Ioo p q := Eq.mpr hx h
    rw [relative,hr.seg.agrees hi]
    exact hr.spread x h
  · have hi : Integrable S (group p q) :=
      ((hr.seg.model hs.analytic).band hs.fit.measurable).int continuous_id
    unfold relative
    rw [region_eq hp,integral_sub hi (integrable_const _),
      integral_const,probReal_univ,one_smul,hr.mean,groupMean,sub_self,mul_zero]
  rw [region_eq hp,region_mass hp]
  apply mul_le_mul_of_nonneg_left _ (mass_pos hp).le
  unfold relative
  rw [hr.mean]
  exact hr.variance.le

theorem relative_den (S : ℝ → ℝ) (z p q v : ℝ) :
    den (region p q) (relative S z) v = den (region p q) S (z+v) := by
  unfold den lk relative
  simp_rw [show ∀ t : ℝ, v-(t-z)=z+v-t by intro;ring]

theorem relative_mean (hs : Measurable S) (hp : p < q) (z v : ℝ) :
    mean (region p q) (relative S z) v = mean (region p q) S (z+v)-z := by
  have hh := pos (region_pos hp) hs (z+v)
  have he (x : ℝ) : lk (relative S z) v x = lk S (z+v) x := by
    unfold lk relative;rw [show v-(S x-z)=z+v-S x by ring]
  apply mul_right_cancel₀ hh.ne'
  rw [←relative_den,mean_mul (region_pos hp) (show Measurable (relative S z) from hs.sub_const z),relative_den,sub_mul,
    mean_mul (region_pos hp) hs]
  simp_rw [he,relative,sub_mul]
  rw [integral_sub (first_int hs _) ((lk_int hs _).const_mul _),integral_const_mul]
  rfl

#print axioms centered_end
#print axioms relative_mean
end AppendixE.Fit
