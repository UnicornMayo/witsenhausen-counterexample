import EDualApply
import EDPl12
import EDPl13
import EDPr12
import EDPr13

namespace AppendixE.Dual
open Set Odds Odds.Arc
set_option maxHeartbeats 4700000
set_option maxRecDepth 8200

theorem row1 {e : Edge} {c : Cuts} (he : Physical e) (hc : e.Box c) (h : R₁ e c) :
    ECheck e c 5.8 Intv.l1 Intv.r1 := by
  obtain ⟨hl,hh⟩ := h.ratio
  obtain ⟨hL,hR⟩ := both he hc (show 5.8 ≤ 5.8 by norm_num) h.spacing.1
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hl12 := e_le verifiedl12 (show Input pl12 (2.4) by
    constructor <;> norm_num [pl12]) hL h.spacing.2 (hh)
    (by norm_num [pl12]) rfl rfl
  have hl13 := g_le verifiedl13 (show Input pl13 (2.4) by
    constructor <;> norm_num [pl13]) hL h.spacing.2 (hh)
    (by norm_num [pl13]) rfl rfl
  have hpl := join Intv.l1 hL
    (hl12.trans (by norm_num [pl12,Intv.val,Intv.l1,Intv.D]))
    (hl13.trans (by norm_num [pl13,Intv.val,Intv.l1,Intv.D]))
  have hr12 := e_le verifiedr12 (show Input pr12 (0.64) by
    constructor <;> norm_num [pr12]) hR h.spacing.2 (show -logRatio c ≤ 0.64 by linarith)
    (by norm_num [pr12]) rfl rfl
  have hr13 := g_le verifiedr13 (show Input pr13 (0.64) by
    constructor <;> norm_num [pr13]) hR h.spacing.2 (show -logRatio c ≤ 0.64 by linarith)
    (by norm_num [pr13]) rfl rfl
  have hpr := join Intv.r1 hR
    (hr12.trans (by norm_num [pr12,Intv.val,Intv.r1,Intv.D]))
    (hr13.trans (by norm_num [pr13,Intv.val,Intv.r1,Intv.D]))
  exact ⟨hpl.1,hpl.2,hpr⟩
end AppendixE.Dual
