import EOddsTerms
import EOddsInputs

/-! Soundness of the directed integer operations for one side and
for the two oriented sides at an edge. -/
noncomputable section
namespace AppendixE.Odds.Intv
open R
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {a d : Terms} {b o : Params} {x r s σ : ℝ} {i j l : R}
namespace Fits

theorem rate (h : Fits b a) : Hit k (0.036*a.ω) := by
  norm_num [Hit,val,k,bin,D]
  constructor <;> linarith only [h.omega.1,h.omega.2]

theorem outer (h : Fits b a) : Hit b.outerD a.outerD := by
  have hs := slopeRate.mul (h.slope h.lo)
  have ht := h.rate.mul (h.nominal h.lo h.lo₀ h.nom₁)
  rw [Terms.outerD,mul_sub,←sub_add,mul_assoc]
  exact ((show Hit (c 65000) 0.065 by odds_constant).sub hs).add ht

theorem middle (h : Fits b a) : Hit b.middleD a.middleD := by
  rw [Terms.middleD,mul_add,mul_assoc]
  exact (slopeRate.mul (h.slope h.hi)).add (h.rate.mul (h.nominal h.hi h.hi₀ h.nom₂.neg))

theorem T (h : Fits b a) (hr : Hit i r) (hs : Hit j s) : Hit (b.T i j) (a.T r s) :=
  (h.χ₃.mul hs).sub (((show Hit (c 7500000) 7.5 by odds_constant).mul
      (h.beta.dampPow (h.beta.zeroLo rfl) h.omega 3)).mul hr)

theorem mean (h : Fits b a) (hr : Hit i r) (hs : Hit j s) (hz : Hit j 0) :
    Hit (b.mean i j) (a.mean r s) := by
  obtain ⟨z,hi,hz'⟩ := h.m₃
  have ht := h.T hr hs
  have hu := (ht.add (twice.mul (hs.dampPow hz h.omega 3))).mul h.base
  have hv := (((show Hit (c 11250000) 11.25 by odds_constant).mul
    (h.beta.dampPow (h.beta.zeroLo rfl) h.omega 4)).mul hs).mul h.q₂
  rw [Terms.mean,hz',←mul_assoc (a.T r s),←add_mul]
  exact ((((h.χ₂.mul hr).add (ht.mul hi)).mul h.m₂).sub (hu.mul h.m₁)).sub hv

theorem pointH (h : Fits b a) (ht : Hit i x) : Hit (b.pointH i) (a.pointH a.e a.g x) := by
  rw [a.point_eq]
  have hq := ht.sq.sub h.base
  have hx := (h.χ₂.mul h.first).mul ht.sq
  have hy := ((h.T h.first h.second).mul ht).mul hq
  have hu := ((twice.mul (h.second.dampPow h.g₀ h.omega 3)).mul h.base).mul ht
  have hv := (((show Hit (c 11250000) 11.25 by odds_constant).mul
    (h.beta.dampPow (h.beta.zeroLo rfl) h.omega 4)).mul h.second).mul hq.sq
  exact ((hx.add hy).sub hu).sub hv

theorem diff (h : Fits b a) : Hit (b.J-c 500000*b.H) 0 := by
  simpa only [mul_zero,sub_zero] using h.g₀.sub (half.mul (h.fourth.zeroLo rfl))

theorem own (h : Fits b a) (ht : Hit i x) : Hit (b.own i) (a.own x) := by
  have hh := h.mean (h.first.sub (half.mul h.third)) (h.second.sub (half.mul h.fourth)) h.diff
  have hg := h.G.dampPow (h.G.zeroLo rfl) h.omega 4
  have he : a.own x = a.pointH a.e a.g x-a.mean (a.e-0.5*a.f) (a.g-0.5*a.h)+a.V +
      a.ω^4*a.G*a.A₄-a.ω^4*a.G*(x^2)^2 := by unfold Terms.own Terms.v; ring
  rw [he]
  exact ((((h.pointH ht).sub hh).add h.v).add (hg.mul h.m₄)).sub (hg.mul ht.sq.sq)

theorem other (h : Fits b a) : Hit b.other a.other :=
  (half.mul (h.mean h.third h.fourth (h.fourth.zeroLo rfl))).add h.v

theorem disp (h : Fits b a) (k : Fits o d) (ht : Hit i x) (hσ : 0 ≤ σ ∧ σ ≤ 1) :
    Hit (b.disp o i) (a.disp d σ x) := by
  have hu : Hit unitR σ := by simpa [Hit,unitR,val,bin,D] using hσ
  exact ((show Hit (c 225000) 0.225 by odds_constant).mul hu).add
    ((show Hit (c 800000) 0.8 by odds_constant).mul ((hu.add (h.own ht)).add k.other))

end Fits

structure Evaluated (a d : Terms) (σ : ℝ) (w : ℤ) (n : Summary) : Prop where
  first : val n.left ≤ a.outerD
  mid : val n.middle ≤ val w+a.middleD+d.middleD
  last : val n.right ≤ d.outerD
  p : |a.disp d σ a.t| ≤ val n.p
  x : |a.disp d σ a.r| ≤ val n.x
  y : |d.disp a σ d.r| ≤ val n.y
  s : |d.disp a σ d.t| ≤ val n.s

theorem evaluate {w : ℤ} {n : Summary} (ha : Fits b a) (hd : Fits o d) (hs : 0 ≤ σ ∧ σ ≤ 1)
    (hh : (summary b o w).fits n = true) : Evaluated a d σ w n := by
  unfold Summary.fits at hh
  obtain ⟨h₁,h₂,h₃,hp,hx,hy,hz⟩ := of_decide_eq_true hh
  refine ⟨(val_le h₁).trans ha.outer.1,?_,(val_le h₃).trans hd.outer.1,
    (ha.disp hd ha.lo hs).abs.2.trans (val_le hp),
    (ha.disp hd ha.hi hs).abs.2.trans (val_le hx),
    (hd.disp ha hd.hi hs).abs.2.trans (val_le hy),
    (hd.disp ha hd.lo hs).abs.2.trans (val_le hz)⟩
  apply (val_le h₂).trans
  change val (w+b.middleD.lo+o.middleD.lo) ≤ _
  simpa only [val,Int.cast_add,add_div] using
    add_le_add (add_le_add (le_refl (val w)) ha.middle.1) hd.middle.1

#print axioms evaluate
end AppendixE.Odds.Intv
