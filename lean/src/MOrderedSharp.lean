import MOrderedBase

/-! Sharp ordered-target penalty. Completing the square gives the exact
deficit and an explicit maximizing interior target. Positive interior mass
alone justifies each denominator in the two factorizations. -/
noncomputable section
namespace MainPaper.Ordered
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

theorem form_zero (u v x h y : ℝ) : form u 0 v x h y = cap u 0 v x y := by
  simp [form,cap]

variable {u m v x h y : ℝ}

private theorem combine {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (r z : ℝ) :
    r*z/A - r*z/B = (B-A)*(r*z)/(A*B) := by
  field_simp

theorem form_split (hu : 0 ≤ u) (hm : 0 < m) (hv : 0 ≤ v) (x h y : ℝ) :
    form u m v x h y = u*v/(u+m+v) *
      ((y-x)^2 - m*((h-x)^2/(u+m) + (y-h)^2/(m+v))) := by
  have hs : 0 < u+m+v := by positivity
  have he := combine hs (by positivity : 0 < u+m) (u*m) ((h-x)^2)
  have hf := combine hs (by positivity : 0 < m+v) (m*v) ((y-h)^2)
  rw [show u+m-(u+m+v) = -v by ring] at he
  rw [show m+v-(u+m+v) = -u by ring] at hf
  unfold form
  rw [add_div,add_div]
  simp only [div_eq_mul_inv,mul_inv_rev] at he hf ⊢
  linarith only [he,hf]

private theorem squares {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (p q : ℝ) :
    p^2/A + q^2/B - (p+q)^2/(A+B) =
      (B*p-A*q)^2/(A*B*(A+B)) := by
  field_simp
  ring

theorem form_deficit (hu : 0 ≤ u) (hm : 0 < m) (hv : 0 ≤ v) (x h y : ℝ) :
    cap u m v x y - form u m v x h y =
      u*v*m/((u+m+v)*(u+m)*(m+v)*(u+v+2*m)) *
        ((m+v)*(h-x) - (u+m)*(y-h))^2 := by
  have hs : 0 < u+m+v := by positivity
  have he := combine (by positivity : 0 < u+v+2*m) hs (u*v) ((y-x)^2)
  rw [show u+m+v-(u+v+2*m) = -m by ring] at he
  have hf := squares (by positivity : 0 < u+m) (by positivity : 0 < m+v) (h-x) (y-h)
  rw [show (h-x)+(y-h) = y-x by ring,show u+m+(m+v)=u+v+2*m by ring] at hf
  rw [form_split hu hm hv,cap]
  have hh := congrArg (fun a => u*v*m/(u+m+v) * a) hf
  simp only [div_eq_mul_inv,mul_inv_rev] at he hh ⊢
  linarith only [he,hh]

theorem form_bounds (hu : 0 ≤ u) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hx : 0 < m → x ≤ h ∧ h ≤ y) :
    0 ≤ form u m v x h y ∧ form u m v x h y ≤ cap u m v x y := by
  rcases hm.eq_or_lt with rfl|hm
  · rw [form_zero]
    exact ⟨by unfold cap; positivity,le_rfl⟩
  obtain ⟨hx,hy⟩ := hx hm
  constructor
  · have h₁ := sub_nonneg.mpr hx
    have h₂ := sub_nonneg.mpr hy
    rw [form_split hu hm hv]
    apply mul_nonneg (by positivity)
    have hA : m*((h-x)^2/(u+m)) ≤ (h-x)^2 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg hu (sq_nonneg (h-x))]
    have hB : m*((y-h)^2/(m+v)) ≤ (y-h)^2 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg hv (sq_nonneg (y-h))]
    linarith only [hA,hB,mul_nonneg h₁ h₂]
  · apply sub_nonneg.mp
    rw [form_deficit hu hm hv]
    positivity

theorem form_sharp (hu : 0 ≤ u) (hm : 0 ≤ m) (hv : 0 ≤ v) (hxy : x ≤ y) :
    ∃ h, x ≤ h ∧ h ≤ y ∧ form u m v x h y = cap u m v x y := by
  rcases hm.eq_or_lt with rfl|hm
  · exact ⟨x,le_rfl,hxy,form_zero _ _ _ _ _⟩
  let h := ((m+v)*x+(u+m)*y)/(u+v+2*m)
  have hd : 0 < u+v+2*m := by positivity
  refine ⟨h, (le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ u+m)]
  · linarith only [mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ m+v)]
  · have he : (m+v)*(h-x) - (u+m)*(y-h) = 0 := by
      have hh : h*(u+v+2*m) = (m+v)*x+(u+m)*y := div_mul_cancel₀ _ hd.ne'
      linarith only [hh]
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [form_deficit hu hm hv,he]
    ring

#print axioms form_zero
#print axioms form_deficit
#print axioms form_bounds
#print axioms form_sharp
end MainPaper.Ordered
