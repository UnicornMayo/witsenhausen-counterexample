import EDualApply
import EDPl52
import EDPl53
import EDPr52
import EDPr53

namespace AppendixE.Dual
open Set Odds Odds.Arc
set_option maxHeartbeats 4700000
set_option maxRecDepth 8200

theorem row5 {e : Edge} {c : Cuts} (he : Physical e) (hc : e.Box c) (h : R₅ e c) :
    ECheck e c 6.4 Intv.l5 Intv.r5 := by
  obtain ⟨hl,hh⟩ := h.ratio
  obtain ⟨hL,hR⟩ := both he hc (show 5.8 ≤ 6.4 by norm_num) h.spacing.1
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hl52 := e_le verifiedl52 (show Input pl52 (6.08) by
    constructor <;> norm_num [pl52]) hL h.spacing.2 (hh)
    (by norm_num [pl52]) rfl rfl
  have hl53 := g_le verifiedl53 (show Input pl53 (6.08) by
    constructor <;> norm_num [pl53]) hL h.spacing.2 (hh)
    (by norm_num [pl53]) rfl rfl
  have hpl := join Intv.l5 hL
    (hl52.trans (by norm_num [pl52,Intv.val,Intv.l5,Intv.D]))
    (hl53.trans (by norm_num [pl53,Intv.val,Intv.l5,Intv.D]))
  have hr52 := e_le verifiedr52 (show Input pr52 (-4.3) by
    constructor <;> norm_num [pr52]) hR h.spacing.2 (neg_le_neg hl)
    (by norm_num [pr52]) rfl rfl
  have hr53 := g_le verifiedr53 (show Input pr53 (-4.3) by
    constructor <;> norm_num [pr53]) hR h.spacing.2 (neg_le_neg hl)
    (by norm_num [pr53]) rfl rfl
  have hpr := join Intv.r5 hR
    (hr52.trans (by norm_num [pr52,Intv.val,Intv.r5,Intv.D]))
    (hr53.trans (by norm_num [pr53,Intv.val,Intv.r5,Intv.D]))
  exact ⟨hpl.1,hpl.2,hpr⟩
end AppendixE.Dual
