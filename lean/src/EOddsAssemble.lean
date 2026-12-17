import EOddsETests
import EOddsNumbers
import EOddsGeometry
import EOddsRates
import EOddsScore
import EOddsFValues
import EHeatRows

/-! The six regions cover every admissible point of the switch box.
All coefficient bounds other than the two scaled first derivatives
are supplied by the analytic and interval results above. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real Set Rank Intv
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500

variable {e : Edge} {c : Cuts} {F H : Primitive} {p r : Params} {w : ℤ}
  {d₀ d₁ Z l h x y i j u v : ℝ}

theorem assemble (he : Physical e) (hc : e.Box c)
    (hf : Represents F e.z e.d 1) (hh : Represents H (-e.w) e.d (-1))
    (hz : Zone e c d₀ d₁ Z l h x y i j u v)
    (hgeo : Geometry d₀ d₁ Z x p r w)
    (hcap : Scalar.Caps d₀ d₁ l h p r ∧ Scalar.Caps d₀ d₁ (-h) (-l) r p)
    (ht : FChecks d₀ d₁ l h p ∧ FChecks d₀ d₁ (-h) (-l) r)
    (hL : Local.capA p e.d (logRatio c)) (hR : Local.capA r e.d (-logRatio c))
    (htest : ECheck e c d₀ p r) :
    Bound e c (margin c (B e c) F H) (score (rowZ e c F H) (rowV e c F H)) p r w d₀ := by
  obtain ⟨ha,hb⟩ := links he hc hf hh (by linarith only [ht.1.pos] : 0 < d₀)
  obtain ⟨hs,hs',hw⟩ := hgeo.apply he hc hz
  obtain ⟨hl,hr⟩ := rates he hc hz ht.1.pos ht.1.absL ht.1.absH hcap
  obtain ⟨hl₁,hl₂,hr₁,hr₂⟩ := htest
  obtain ⟨hl₃,hl₄⟩ := f_left he hc hz ht.1
  obtain ⟨hr₃,hr₄⟩ := f_right he hc hz ht.2
  exact ⟨_,_,ha.localData.fits hs ⟨hL,hl₁,hl₂,hl₃,hl₄,hl.k,hl.g,hl.gamma⟩,
    hb.localData.fits hs' ⟨hR,hr₁,hr₂,hr₃,hr₄,hr.k,hr.g,hr.gamma⟩,rank_input ha hb hw⟩

theorem ETests.requirement (ht : ETests) : Requirement := by
  intro e he c hc F H hf hh
  exact ⟨fun hz => assemble he hc hf hh hz geo1 Scalar.caps1 fs1
      (alphaL1 hz) (alphaR1 hz) (ht.one he hc hz),
    fun hz => assemble he hc hf hh hz geo2 Scalar.caps2 fs2
      (alphaL2 hz) (alphaR2 hz) (ht.two he hc hz),
    fun hz => assemble he hc hf hh hz geo3 Scalar.caps3 fs3
      (alphaL3 hz) (alphaR3 hz) (ht.three he hc hz),
    fun hz => assemble he hc hf hh hz geo4 Scalar.caps4 fs4
      (alphaL4 hz) (alphaR4 hz) (ht.four he hc hz),
    fun hz => assemble he hc hf hh hz geo5 Scalar.caps5 fs5
      (alphaL5 hz) (alphaR5 hz) (ht.five he hc hz),
    fun hz => assemble he hc hf hh hz geo6 Scalar.caps6 fs6
      (alphaL6 hz) (alphaR6 hz) (ht.six he hc hz)⟩

theorem ETests.paths (ht : ETests) : Price.Paths := Arc.paths ht.requirement

#print axioms assemble
#print axioms ETests.paths
end AppendixE.Odds.Arc
