import EOddsAtomic

/-! The first derivative is a linear functional of the three mass
velocities. This identifies it with the manuscript coordinate gradient. -/
noncomputable section
namespace AppendixE.Odds.Arc
open Real MeasureTheory Set Filter Topology Rank
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

variable {e : Edge} {c : Cuts}

def flux (e : Edge) (c : Cuts) (F H : Primitive) : Cuts :=
  let a := G (c 0)
  let b := G (c 1)
  let s := G (c 2)
  let L := logRatio c
  let w := (F.H b L-F.H a L)-(H.H s (-L)-H.H b (-L))
  let p := e.d^2*J e.d (b-a) (s-b) 1 0 + w/(b-a)
  let q := e.d^2*J e.d (b-a) (s-b) 0 1 - w/(s-b)
  ![-p-F.S a L,p-q+F.S b L-H.S b (-L),q+H.S s (-L)]

theorem first (e : Edge) (hc : e.Box c) (δ : Cuts) (F H : Primitive) :
    ∃ r, Rank.Two (Odds.along e c δ F H) 0 (∑ i, flux e c F H i*δ i) r := by
  let a := G (c 0)
  let b := G (c 1)
  let s := G (c 2)
  have hm : 0 < b-a := sub_pos.mpr (stateLaw.strict hc.ordered.1)
  have hn : 0 < s-b := sub_pos.mpr (stateLaw.strict hc.ordered.2)
  have hr := Rank.ratio_two hm hn (δ 1-δ 0) (δ 2-δ 1)
  have ha := Rank.varying F (Rank.affine a (δ 0) 0) (Rank.affine b (δ 1) 0) hr
  have hb := Rank.varying H (Rank.affine b (δ 1) 0) (Rank.affine s (δ 2) 0) hr.neg
  have h₀ := Rank.Two.scale (e.d^2) (Rank.Overlap.derivative phi_law (shifted_law e.d)
    hm hn (δ 1-δ 0) (δ 2-δ 1))
  have hh : Rank.ratio (b-a) (s-b) (δ 1-δ 0) (δ 2-δ 1) 0 = logRatio c := by
    change _ = log ((b-a)/(s-b))
    simp only [Rank.ratio,line,mul_zero,add_zero,Real.log_div hm.ne' hn.ne']
  refine ⟨_,((h₀.add ha).add hb).adjust ?_ rfl⟩
  rw [←J,linear_J hm hn]
  simp [Rank.linear,hh,Fin.sum_univ_three,flux]
  unfold a b s;ring

theorem coordinate {P : Cuts → ℝ} {g : Cuts} (h : ∀ δ : Cuts,
    HasDerivAt (atLine P c δ) (∑ i, g i*δ i) 0) : Price.gradient P c = g := by
  ext i
  let δ : Cuts := fun j => if j=i then 1 else 0
  have hh := h δ
  have he (t : ℝ) : Function.update (G ∘ c) i t =
      (fun j => G (c j)+δ j*(t-G (c i))) := by
    ext j
    by_cases hji : j=i
    · subst j; simp [δ]
    simp [δ,hji]
  change deriv (fun t => P (Function.update (G ∘ c) i t)) (G (c i)) = _
  simp_rw [he]
  rw [show (0:ℝ) = G (c i)-G (c i) by ring] at hh
  have ht := (hh.comp (h:=fun t => t-G (c i)) (G (c i))
    ((hasDerivAt_id' _).sub_const (G (c i)))).deriv
  simpa [δ,Function.comp_def,atLine] using ht

#print axioms coordinate
end AppendixE.Odds.Arc
