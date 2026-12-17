import EOddsOrient

/-! The positions, before multiplying by the local slope ratio,
and the base margin at the common switch. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Set Intv End.Ref
set_option maxHeartbeats 2200000

def Pad (a : R) (x y : ℝ) : Prop := val a.lo ≤ x ∧ y ≤ val a.hi ∧ Hit a 0

def Geometry (d₀ d₁ Z a : ℝ) (p r : Params) (w : ℤ) : Prop :=
  let z := max (-3.75) (a-d₁/2-0.6)
  let M := max 0 (0.06*Z-0.08*d₀)
  let A := min (0.08*z) (0.14*z)
  let B := 0.14*Z
  let C := -min 2.91 (0.14*(Z+d₁))
  let D := -0.08*(a+d₀/2-0.6)
  0 ≤ Z ∧ Pad p.outer (0.036*(A-4.4)) (0.036*(B-1.9)) ∧
  Pad p.shared (0.036*(A+d₀/2-0.6)) (0.036*(B+d₁/2+0.6)) ∧
  Pad r.outer (0.036*(C-4.81)) (0.036*(D-2.16)) ∧
  Pad r.shared (0.036*(C+d₀/2-0.6)) (0.036*(D+d₁/2+0.6)) ∧
  Hit p.J 0 ∧ Hit r.J 0 ∧ val w ≤ 0.08*d₀-0.21-0.08*0.036*(d₁+M)

theorem Pad.hit {a : R} {x y t : ℝ} (h : Pad a x y) (ht : t ∈ Icc x y) : Hit a t :=
  ⟨h.1.trans ht.1,ht.2.trans h.2.1⟩

theorem Geometry.apply {e : Edge} {c : Cuts} {p r : Params} {w : ℤ}
    {d₀ d₁ Z l h a b i j u' v' : ℝ}
    (hg : Geometry d₀ d₁ Z a p r w) (he : Physical e) (hc : e.Box c)
    (hz : Zone e c d₀ d₁ Z l h a b i j u' v') :
    (leftSide e c d₀).Shape p ∧ (rightSide e c d₀).Shape r ∧
      val w ≤ 0.08*e.d-0.21-0.08*(v e.z (c 1)+v (-e.w) (-(c 1))) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hg
  obtain ⟨hx,hy,hu,hv,hw⟩ := shape he hc hz h₀
  exact ⟨⟨h₁.hit hx,h₂.hit hy,h₁.2.2,h₂.2.2,⟨h₁.2.2.1,h₂.2.2.2⟩,h₅⟩,
    ⟨h₃.hit hu,h₄.hit hv,h₃.2.2,h₄.2.2,⟨h₃.2.2.1,h₄.2.2.2⟩,h₆⟩,
    by linarith only [hz.spacing.1,h₇,hw]⟩

theorem geo1 : Geometry 5.8 6.4 12 (-0.96) l1 r1 w1 := by
  norm_num [Geometry,Pad,Hit,Params.J,Intv.val,Intv.D,l1,r1,w1,max_def,min_def]

theorem geo2 : Geometry 5.8 6.1 10 7 l2 r2 w2 := by
  norm_num [Geometry,Pad,Hit,Params.J,Intv.val,Intv.D,l2,r2,w2,max_def,min_def]

theorem geo3 : Geometry 6.1 6.4 12 7 l3 r3 w3 := by
  norm_num [Geometry,Pad,Hit,Params.J,Intv.val,Intv.D,l3,r3,w3,max_def,min_def]

theorem geo4 : Geometry 6.4 8.26 17 (-0.96) l4 r4 w4 := by
  norm_num [Geometry,Pad,Hit,Params.J,Intv.val,Intv.D,l4,r4,w4,max_def,min_def]

theorem geo5 : Geometry 6.4 6.75 17 13 l5 r5 w5 := by
  norm_num [Geometry,Pad,Hit,Params.J,Intv.val,Intv.D,l5,r5,w5,max_def,min_def]

theorem geo6 : Geometry 6.75 8.26 17 13 l6 r6 w6 := by
  norm_num [Geometry,Pad,Hit,Params.J,Intv.val,Intv.D,l6,r6,w6,max_def,min_def]

#print axioms Geometry.apply
#print axioms geo6
end AppendixE.Odds.Arc
