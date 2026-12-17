import EDualApply
import EDPl62
import EDPl63
import EDPr62
import EDPr63

namespace AppendixE.Dual
open Set Odds Odds.Arc
set_option maxHeartbeats 4700000
set_option maxRecDepth 8200

theorem row6 {e : Edge} {c : Cuts} (he : Physical e) (hc : e.Box c) (h : R₆ e c) :
    ECheck e c 6.75 Intv.l6 Intv.r6 := by
  obtain ⟨hl,hh⟩ := h.ratio
  obtain ⟨hL,hR⟩ := both he hc (show 5.8 ≤ 6.75 by norm_num) h.spacing.1
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hl62 := e_le verifiedl62 (show Input pl62 (6.75) by
    constructor <;> norm_num [pl62]) hL h.spacing.2 (hh)
    (by norm_num [pl62]) rfl rfl
  have hl63 := g_le verifiedl63 (show Input pl63 (6.75) by
    constructor <;> norm_num [pl63]) hL h.spacing.2 (hh)
    (by norm_num [pl63]) rfl rfl
  have hpl := join Intv.l6 hL
    (hl62.trans (by norm_num [pl62,Intv.val,Intv.l6,Intv.D]))
    (hl63.trans (by norm_num [pl63,Intv.val,Intv.l6,Intv.D]))
  have hr62 := e_le verifiedr62 (show Input pr62 (-4.3) by
    constructor <;> norm_num [pr62]) hR h.spacing.2 (neg_le_neg hl)
    (by norm_num [pr62]) rfl rfl
  have hr63 := g_le verifiedr63 (show Input pr63 (-4.3) by
    constructor <;> norm_num [pr63]) hR h.spacing.2 (neg_le_neg hl)
    (by norm_num [pr63]) rfl rfl
  have hpr := join Intv.r6 hR
    (hr62.trans (by norm_num [pr62,Intv.val,Intv.r6,Intv.D]))
    (hr63.trans (by norm_num [pr63,Intv.val,Intv.r6,Intv.D]))
  exact ⟨hpl.1,hpl.2,hpr⟩
end AppendixE.Dual
