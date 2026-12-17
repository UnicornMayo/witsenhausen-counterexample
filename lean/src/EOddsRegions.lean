import EOddsLog

/-! The physical odds inequality and all six combinations of spacing,
log ratio and shared-cut range in the endpoint arithmetic. -/
noncomputable section
namespace AppendixE.Odds
open Set
set_option maxHeartbeats 1900000
variable {e : Edge} {c : Cuts}

abbrev R₁ (e : Edge) (c : Cuts) := Zone e c 5.8 6.4 12 (-0.64) 2.4 (-0.96) 15.8 4.2 4.46 8.2 8.61
abbrev R₂ (e : Edge) (c : Cuts) := Zone e c 5.8 6.1 10 2.4 3.75 7 13.65 4.2 4.46 8.05 8.46
abbrev R₃ (e : Edge) (c : Cuts) := Zone e c 6.1 6.4 12 2.4 4.5 7 15.8 4.35 4.61 8.2 8.61
abbrev R₄ (e : Edge) (c : Cuts) := Zone e c 6.4 8.26 17 (-0.64) 4.3 (-0.96) 21.73 4.5 4.76 9.13 9.54
abbrev R₅ (e : Edge) (c : Cuts) := Zone e c 6.4 6.75 17 4.3 6.08 13 20.975 4.5 4.76 8.375 8.785
abbrev R₆ (e : Edge) (c : Cuts) := Zone e c 6.75 8.26 17 4.3 6.75 13 21.73 4.675 4.935 9.13 9.54

theorem short (he : Physical e) (hc : e.Box c) (hd : e.d ≤ 6.4) :
    logRatio c ∈ Ioo (-0.64) 4.5 ∧ (R₁ e c ∨ R₂ e c ∨ R₃ e c) := by
  have h := he.1.within
  have hD : e.d ∈ Icc 5.8 6.4 := ⟨h.gap.1,hd⟩
  have hz := h.short hd
  have hb : c 1 ≤ 15.8 := by linarith only [middle_cap hc hd hz]
  have hw : Widths c 4.2 4.46 8.2 8.61 := by apply widths hc hD <;> norm_num
  have hl := lower₁.trans_le (hw.lower hc.middle.1)
  have hu := (hw.upper hb).trans_lt upper₁
  refine ⟨⟨hl,hu⟩,?_⟩
  rcases _root_.le_total (logRatio c) 2.4 with hh|hh
  · exact .inl ⟨hD,hz,⟨hl.le,hh⟩,⟨hc.middle.1,hb⟩,hw⟩
  have ha := hw.locate locate₁ hh
  right
  rcases _root_.le_total e.d 6.1 with hh'|hh'
  · have hz' : e.z ≤ 10 := by
      by_contra! hh''
      have houter := he.1.outer hh''.le
      rw [min_eq_left hz] at houter
      unfold Edge.d at hh'
      linarith
    have hb' : c 1 ≤ 13.65 := by linarith only [middle_cap hc hh' hz']
    have h₁ : e.d ∈ Icc 5.8 6.1 := ⟨h.gap.1,hh'⟩
    have h₂ : Widths c 4.2 4.46 8.05 8.46 := by apply widths hc h₁ <;> norm_num
    exact .inl ⟨h₁,hz',⟨hh,(h₂.upper hb').trans upper₁ₐ.le⟩,⟨ha.le,hb'⟩,h₂⟩
  have h₃ : e.d ∈ Icc 6.1 6.4 := ⟨hh',hd⟩
  exact .inr ⟨h₃,hz,⟨hh,hu.le⟩,⟨ha.le,hb⟩,by apply widths hc h₃ <;> norm_num⟩

theorem long (he : Physical e) (hc : e.Box c) (hd : 6.4 ≤ e.d) :
    logRatio c ∈ Ioo (-0.64) 6.75 ∧ (R₄ e c ∨ R₅ e c ∨ R₆ e c) := by
  have h := he.1.within
  have hD : e.d ∈ Icc 6.4 8.26 := ⟨hd,h.gap.2⟩
  have hz := h.mean.2
  have hb : c 1 ≤ 21.73 := by linarith only [middle_cap hc h.gap.2 hz]
  have hw : Widths c 4.5 4.76 9.13 9.54 := by apply widths hc hD <;> norm_num
  have hl := lower₂.trans_le (hw.lower hc.middle.1)
  have hu := (hw.upper hb).trans_lt upper₂
  refine ⟨⟨hl,hu⟩,?_⟩
  rcases _root_.le_total (logRatio c) 4.3 with hh|hh
  · exact .inl ⟨hD,hz,⟨hl.le,hh⟩,⟨hc.middle.1,hb⟩,hw⟩
  have ha := hw.locate locate₂ hh
  right
  rcases _root_.le_total e.d 6.75 with hh'|hh'
  · have hb' : c 1 ≤ 20.975 := by linarith only [middle_cap hc hh' hz]
    have h₁ : e.d ∈ Icc 6.4 6.75 := ⟨hd,hh'⟩
    have h₂ : Widths c 4.5 4.76 8.375 8.785 := by apply widths hc h₁ <;> norm_num
    exact .inl ⟨h₁,hz,⟨hh,(h₂.upper hb').trans upper₂ₐ.le⟩,⟨ha.le,hb'⟩,h₂⟩
  have h₃ : e.d ∈ Icc 6.75 8.26 := ⟨hh',h.gap.2⟩
  exact .inr ⟨h₃,hz,⟨hh,hu.le⟩,⟨ha.le,hb⟩,by apply widths hc h₃ <;> norm_num⟩

theorem physical (he : Physical e) (hc : e.Box c) :
    logRatio c ∈ Ioo (-0.64) 6.75 ∧ (e.d ≤ 6.4 → logRatio c < 4.5) ∧
    ((R₁ e c ∨ R₂ e c ∨ R₃ e c) ∨ (R₄ e c ∨ R₅ e c ∨ R₆ e c)) := by
  have hh := fun h => (short he hc h).1.2
  rcases _root_.le_total e.d 6.4 with hd|hd
  · obtain ⟨⟨hl,hu⟩,hf⟩ := short he hc hd
    exact ⟨⟨hl,by linarith⟩,hh,.inl hf⟩
  exact ⟨(long he hc hd).1,hh,.inr (long he hc hd).2⟩

#print axioms physical
end AppendixE.Odds
