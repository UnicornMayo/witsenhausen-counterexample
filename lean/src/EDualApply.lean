import EDualComparison

noncomputable section
namespace AppendixE.Dual
open Set MeasureTheory Real End.Heat Odds Odds.Arc AppendixA
set_option maxHeartbeats 3100000
set_option maxRecDepth 8100
variable {a : Odds.Arc.Local} {p : Params} {h d₀ : ℝ} {e : Edge} {c : Cuts}

theorem e_le (ht : p.Tested) (hi : Input p h) (ha : OK a p.a)
    (hu : a.d ≤ p.b) (hl : a.L ≤ h) (hp : 0 ≤ p.l) (hU : p.U=1) (hV : p.V=0) :
    a.e ≤ p.l/2 := by
  have he : p.poly = p₂ := by funext d x;simp [Params.poly,hU,hV]
  have hv := upper_bound ht hi ha hu hl hp (by rw [he];exact int₂ _)
  rw [he] at hv
  rw [Odds.Arc.Local.e,(derive _ _).1,div_le_iff₀ ha.k]
  linarith only [hv]

theorem g_le (ht : p.Tested) (hi : Input p h) (ha : OK a p.a)
    (hu : a.d ≤ p.b) (hl : a.L ≤ h) (hp : 0 ≤ p.l) (hU : p.U=0) (hV : p.V=1) :
    a.g ≤ p.l/6 := by
  have he : p.poly = p₃ := by funext d x;simp [Params.poly,hU,hV]
  have hv := upper_bound ht hi ha hu hl hp (by rw [he];exact int₃ _)
  rw [he] at hv
  rw [Odds.Arc.Local.g,(derive _ _).2,div_le_iff₀ ha.k]
  linarith only [hv]

theorem both (he : Physical e) (hc : e.Box c) (hm : 5.8 ≤ d₀) (hd : d₀ ≤ e.d)
    (hl : |logRatio c| ≤ d₀) (hs : |logRatio c| ≤ d₀*(d₀/2-2.2)) :
    OK (leftSide e c d₀) d₀ ∧ OK (rightSide e c d₀) d₀ := by
  have hp : 0 < d₀ := by linarith
  have hq := hp.trans_le hd
  have ht : |logRatio c| ≤ e.d*(e.d/2-2.2) :=
    hs.trans (mul_le_mul hd (by linarith) (by linarith) hq.le)
  obtain ⟨ha,hb⟩ := sides_regular he hc hp
  exact ⟨⟨ha.kappa,leftK hc d₀,rfl,hl,⟨hm,hd,ha.high⟩,ht⟩,
    hb.kappa,rightK hc d₀,(sigma_symm hq hp _).symm,by rw [rightSide];dsimp; rwa [abs_neg],
    ⟨hm,hd,hb.high⟩,by rw [rightSide];dsimp;rwa [abs_neg]⟩

theorem join {a : Odds.Arc.Local} (p : Intv.Params) (h : OK a d₀)
    (he : a.e ≤ Intv.val p.e) (hg : a.g ≤ Intv.val p.g) :
    Intv.Hit p.E a.e ∧ Intv.Hit p.J a.g := by
  obtain ⟨hu,hv⟩ := low_bound h
  exact ⟨⟨by simpa [Intv.Params.E,Intv.val] using hu,he⟩,
    by simpa [Intv.Params.J,Intv.val,Intv.D] using hv,hg⟩

#print axioms e_le
end AppendixE.Dual
