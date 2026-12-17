import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! An abstract strict gap. Compactness is needed only for the set of
kernel vectors. Orthogonality tests put this set in the closure of the
images of outside variations. Approximate these vectors with a uniform
bound on the input norms, then use both signs of each outside variation. -/

namespace MainPaper.Strict
open Set
set_option maxHeartbeats 1400000

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : E →L[ℝ] H) (D F : Submodule ℝ E)

theorem uniform_approx [CompleteSpace H] {K : Set H} (hk : IsCompact K)
    (hout : ∀ k ∈ K, ∀ g : H, (∀ h ∈ D, inner ℝ g (A h) = 0) → inner ℝ g k = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ∈ K, ∃ h ∈ D, ‖h‖ ≤ B ∧ ‖k - A h‖ ≤ ε := by
  let V := D.map A.toLinearMap
  have hcl : ∀ k ∈ K, k ∈ V.topologicalClosure := by
    intro k hk'
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro g hg
    apply hout k hk' g
    exact fun h hh ↦ (V.mem_orthogonal' g).mp hg _ (Submodule.mem_map_of_mem hh)
  let W := fun B : ℝ ↦ {k | ∃ h ∈ D, ‖h‖ ≤ B ∧ dist k (A h) < ε}
  have hwo : ∀ B, IsOpen (W B) := by
    intro B
    rw [isOpen_iff_mem_nhds]
    rintro k ⟨h,hd,hb,he'⟩
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
      (show k ∈ Metric.ball (A h) ε from he')) ?_
    exact fun _ hx ↦ ⟨h,hd,hb,hx⟩
  have hcover : K ⊆ ⋃ B, W B := by
    intro k hk'
    have h := hcl k hk'
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at h
    obtain ⟨v,hv,hkv⟩ := h ε he
    obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp (show v ∈ D.map A.toLinearMap from hv)
    exact mem_iUnion.mpr ⟨‖f‖, f, hf, le_rfl, hkv⟩
  have hmo : Monotone W := by
    intro a b hab
    rintro k ⟨h,hd,hb,he'⟩
    exact ⟨h,hd,hb.trans hab,he'⟩
  obtain ⟨B,hB⟩ := hk.elim_directed_cover W hwo hcover hmo.directed_le
  refine ⟨max B 0, le_max_right _ _, fun k hk' ↦ ?_⟩
  obtain ⟨h,hd,hb,he'⟩ := hB hk'
  rw [dist_eq_norm] at he'
  exact ⟨h,hd,le_max_of_le_left hb,he'.le⟩

private theorem one_sign (hA : ∀ f, ‖A f‖ ≤ ‖f‖) {f h : E}
    (hf : ‖f‖ = 1) (ho : inner ℝ f h = 0) (t : ℝ) :
    2*t*inner ℝ (A f) (A h) ≤ 1-‖A f‖^2 + (t*‖h‖)^2 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (hA (f + t • h)) 2
  rw [map_add, map_smul, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
    real_inner_smul_right, ho, hf, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs] at he
  linarith only [he, mul_nonneg (sq_nonneg t) (sq_nonneg ‖A h‖)]

private theorem estimate (hA : ∀ f, ‖A f‖ ≤ ‖f‖) {f h : E}
    (hf : ‖f‖ = 1) (ho : inner ℝ f h = 0)
    {B ε δ : ℝ} (hδ : 0 < δ) (hb : ‖h‖ ≤ B)
    {k : H} (he : ‖k - A h‖ ≤ ε) :
    |inner ℝ (A f) k| ≤ (1-‖A f‖^2+(δ*B)^2)/(2*δ)+ε := by
  have h1 := one_sign A hA hf ho δ
  have h2 := one_sign A hA hf ho (-δ)
  have h3 := pow_le_pow_left₀ (mul_nonneg hδ.le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hb hδ.le) 2
  have hh : |inner ℝ (A f) (A h)| ≤ (1-‖A f‖^2+(δ*B)^2)/(2*δ) := by
    rw [abs_le, neg_le, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor
    · linarith only [h2,h3]
    · linarith only [h1,h3]
  have hh' : |inner ℝ (A f) (k - A h)| ≤ ε :=
    (abs_real_inner_le_norm _ _).trans <| (mul_le_mul ((hA f).trans hf.le) he
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc
    _ = |inner ℝ (A f) (A h) + inner ℝ (A f) (k - A h)| := by
      rw [inner_sub_right, add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hh hh')

private theorem absorb {C ε B δ z : ℝ} (hC : 0 ≤ C)
    (he : C*ε ≤ 1/4) (hd : 0 < δ) (hB : δ*B^2 ≤ ε)
    (hz : z ≤ C * ((1-z + (δ*B)^2)/(2*δ) + ε)) :
    z ≤ (C+δ)/(C+2*δ) := by
  have h1 : 2*δ*z ≤ C*(1-z+(δ*B)^2) + 2*δ*C*ε := by
    refine (mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*δ by positivity)).trans_eq ?_
    field_simp
  have h2 := mul_le_mul_of_nonneg_left hB (mul_nonneg hC hd.le)
  have h3 := mul_le_mul_of_nonneg_left he hd.le
  rw [le_div_iff₀ (by positivity)]
  linarith only [h1,h2,h3,hd]

/-- A contraction has a uniform strict gap on the closure of F if it
is tested by a compact family approximable from outside F. -/
theorem gap [CompleteSpace E] [CompleteSpace H]
    (hA : ∀ f, ‖A f‖ ≤ ‖f‖)
    (hd : ∀ f ∈ F, ∀ h ∈ D, inner ℝ f h = 0)
    {K : Set H} (hk : IsCompact K)
    (hout : ∀ k ∈ K, ∀ g : H, (∀ h ∈ D, inner ℝ g (A h) = 0) → inner ℝ g k = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f ∈ F, ∀ M : ℝ, 0 ≤ M → (∀ k ∈ K, |inner ℝ (A f) k| ≤ M) →
      ‖A f‖ ^ 2 ≤ C * ‖f‖ * M) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ f ∈ F.topologicalClosure, ‖A f‖^2 ≤ ρ * ‖f‖^2 := by
  let ε := 1/(4*(C+1))
  have he : 0 < ε := by unfold ε; positivity
  have he' : C*ε ≤ 1/4 := by
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨B,_,hB⟩ := uniform_approx A D hk hout he
  let δ := ε/(B^2+1)
  have ht : 0 < δ := by unfold δ; positivity
  have ht' : δ*B^2 ≤ ε := by
    unfold δ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  let ρ := (C+δ)/(C+2*δ)
  have hρ : ρ < 1 := by
    unfold ρ
    rw [div_lt_one (by positivity)]
    linarith
  have hunit (f : E) (hf : f ∈ F) (hn : ‖f‖ = 1) : ‖A f‖^2 ≤ ρ := by
    apply absorb hC he' ht ht'
    let M := (1-‖A f‖^2+(δ*B)^2)/(2*δ)+ε
    have hm : 0 ≤ M := by
      have hsq : ‖A f‖^2 ≤ 1 := by
        simpa only [hn, one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hA f) 2
      have hp := sub_nonneg.mpr hsq
      unfold M
      positivity
    have h := hbound f hf M hm (by
      intro k hk'
      obtain ⟨u,hu,hb,he''⟩ := hB k hk'
      exact estimate A hA hn (hd f hf u hu) ht hb he'')
    rwa [hn,mul_one] at h
  refine ⟨ρ, by unfold ρ; positivity, hρ, ?_⟩
  have hcl : IsClosed {f : E | ‖A f‖^2 ≤ ρ * ‖f‖^2} :=
    isClosed_le (A.continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  intro f hf
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf
  refine (closure_minimal ?_ hcl) hf
  intro v hv
  change ‖A v‖^2 ≤ ρ * ‖v‖^2
  by_cases hz : v = 0
  · simp [hz]
  have hvp := norm_pos_iff.mpr hz
  have h := hunit (‖v‖⁻¹ • v) (F.smul_mem _ hv) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne'])
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), ← div_eq_inv_mul,
    div_pow] at h
  exact (div_le_iff₀ (pow_pos hvp 2)).mp h

#print axioms MainPaper.Strict.gap
end MainPaper.Strict
