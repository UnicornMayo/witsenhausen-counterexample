import EDualApply
import EDPl22
import EDPl23
import EDPr22
import EDPr23

namespace AppendixE.Dual
open Set Odds Odds.Arc
set_option maxHeartbeats 4700000
set_option maxRecDepth 8200

theorem row2 {e : Edge} {c : Cuts} (he : Physical e) (hc : e.Box c) (h : R₂ e c) :
    ECheck e c 5.8 Intv.l2 Intv.r2 := by
  obtain ⟨hl,hh⟩ := h.ratio
  obtain ⟨hL,hR⟩ := both he hc (show 5.8 ≤ 5.8 by norm_num) h.spacing.1
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hl22 := e_le verifiedl22 (show Input pl22 (3.75) by
    constructor <;> norm_num [pl22]) hL h.spacing.2 (hh)
    (by norm_num [pl22]) rfl rfl
  have hl23 := g_le verifiedl23 (show Input pl23 (3.75) by
    constructor <;> norm_num [pl23]) hL h.spacing.2 (hh)
    (by norm_num [pl23]) rfl rfl
  have hpl := join Intv.l2 hL
    (hl22.trans (by norm_num [pl22,Intv.val,Intv.l2,Intv.D]))
    (hl23.trans (by norm_num [pl23,Intv.val,Intv.l2,Intv.D]))
  have hr22 := e_le verifiedr22 (show Input pr22 (-2.4) by
    constructor <;> norm_num [pr22]) hR h.spacing.2 (neg_le_neg hl)
    (by norm_num [pr22]) rfl rfl
  have hr23 := g_le verifiedr23 (show Input pr23 (-2.4) by
    constructor <;> norm_num [pr23]) hR h.spacing.2 (neg_le_neg hl)
    (by norm_num [pr23]) rfl rfl
  have hpr := join Intv.r2 hR
    (hr22.trans (by norm_num [pr22,Intv.val,Intv.r2,Intv.D]))
    (hr23.trans (by norm_num [pr23,Intv.val,Intv.r2,Intv.D]))
  exact ⟨hpl.1,hpl.2,hpr⟩
end AppendixE.Dual
