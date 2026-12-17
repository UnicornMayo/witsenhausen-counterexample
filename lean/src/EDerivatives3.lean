import EDualApply
import EDPl32
import EDPl33
import EDPr32
import EDPr33

namespace AppendixE.Dual
open Set Odds Odds.Arc
set_option maxHeartbeats 4700000
set_option maxRecDepth 8200

theorem row3 {e : Edge} {c : Cuts} (he : Physical e) (hc : e.Box c) (h : R₃ e c) :
    ECheck e c 6.1 Intv.l3 Intv.r3 := by
  obtain ⟨hl,hh⟩ := h.ratio
  obtain ⟨hL,hR⟩ := both he hc (show 5.8 ≤ 6.1 by norm_num) h.spacing.1
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hl32 := e_le verifiedl32 (show Input pl32 (4.5) by
    constructor <;> norm_num [pl32]) hL h.spacing.2 (hh)
    (by norm_num [pl32]) rfl rfl
  have hl33 := g_le verifiedl33 (show Input pl33 (4.5) by
    constructor <;> norm_num [pl33]) hL h.spacing.2 (hh)
    (by norm_num [pl33]) rfl rfl
  have hpl := join Intv.l3 hL
    (hl32.trans (by norm_num [pl32,Intv.val,Intv.l3,Intv.D]))
    (hl33.trans (by norm_num [pl33,Intv.val,Intv.l3,Intv.D]))
  have hr32 := e_le verifiedr32 (show Input pr32 (-2.4) by
    constructor <;> norm_num [pr32]) hR h.spacing.2 (neg_le_neg hl)
    (by norm_num [pr32]) rfl rfl
  have hr33 := g_le verifiedr33 (show Input pr33 (-2.4) by
    constructor <;> norm_num [pr33]) hR h.spacing.2 (neg_le_neg hl)
    (by norm_num [pr33]) rfl rfl
  have hpr := join Intv.r3 hR
    (hr32.trans (by norm_num [pr32,Intv.val,Intv.r3,Intv.D]))
    (hr33.trans (by norm_num [pr33,Intv.val,Intv.r3,Intv.D]))
  exact ⟨hpl.1,hpl.2,hpr⟩
end AppendixE.Dual
