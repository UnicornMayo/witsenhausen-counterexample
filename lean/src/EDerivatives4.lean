import EDualApply
import EDPl42
import EDPl43
import EDPr42
import EDPr43

namespace AppendixE.Dual
open Set Odds Odds.Arc
set_option maxHeartbeats 4700000
set_option maxRecDepth 8200

theorem row4 {e : Edge} {c : Cuts} (he : Physical e) (hc : e.Box c) (h : R₄ e c) :
    ECheck e c 6.4 Intv.l4 Intv.r4 := by
  obtain ⟨hl,hh⟩ := h.ratio
  obtain ⟨hL,hR⟩ := both he hc (show 5.8 ≤ 6.4 by norm_num) h.spacing.1
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hl42 := e_le verifiedl42 (show Input pl42 (4.3) by
    constructor <;> norm_num [pl42]) hL h.spacing.2 (hh)
    (by norm_num [pl42]) rfl rfl
  have hl43 := g_le verifiedl43 (show Input pl43 (4.3) by
    constructor <;> norm_num [pl43]) hL h.spacing.2 (hh)
    (by norm_num [pl43]) rfl rfl
  have hpl := join Intv.l4 hL
    (hl42.trans (by norm_num [pl42,Intv.val,Intv.l4,Intv.D]))
    (hl43.trans (by norm_num [pl43,Intv.val,Intv.l4,Intv.D]))
  have hr42 := e_le verifiedr42 (show Input pr42 (0.64) by
    constructor <;> norm_num [pr42]) hR h.spacing.2 (show -logRatio c ≤ 0.64 by linarith)
    (by norm_num [pr42]) rfl rfl
  have hr43 := g_le verifiedr43 (show Input pr43 (0.64) by
    constructor <;> norm_num [pr43]) hR h.spacing.2 (show -logRatio c ≤ 0.64 by linarith)
    (by norm_num [pr43]) rfl rfl
  have hpr := join Intv.r4 hR
    (hr42.trans (by norm_num [pr42,Intv.val,Intv.r4,Intv.D]))
    (hr43.trans (by norm_num [pr43,Intv.val,Intv.r4,Intv.D]))
  exact ⟨hpl.1,hpl.2,hpr⟩
end AppendixE.Dual
