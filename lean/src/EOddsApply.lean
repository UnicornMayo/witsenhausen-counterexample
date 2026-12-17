import EOddsEvaluation
import EOddsEnvelope

/-! The real endpoint inequalities implied by the six integer certificates. -/
noncomputable section
namespace AppendixE.Odds.Intv
open Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

structure Match (a b : Terms) (σ : ℝ) (w : ℤ) (D : Cuts) (v : Values) : Prop where
  first : a.outerD ≤ D 0
  mid : val w+a.middleD+b.middleD ≤ D 1
  last : b.outerD ≤ D 2
  p : σ*v 0 = a.disp b σ a.t
  x : σ*v 1 = a.disp b σ a.r
  y : σ*v 2 = b.disp a σ b.r
  s : σ*v 3 = b.disp a σ b.t

def Pass (n : Summary) (P Q S A B Y : ℝ) :=
    0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ S ∧ 0 < val n.left ∧ 0 < val n.middle ∧ 0 < val n.right ∧
    P*(val n.p)^2/val n.left+S*(val n.s)^2/val n.right ≤ A ∧
    Q*(val n.x)^2/val n.middle ≤ B ∧ Q*(val n.y)^2/val n.middle ≤ Y

private theorem scale {D δ v t u σ R : ℝ}
    (hp : 0 < δ) (hd : δ ≤ D) (hr : 0 ≤ R)
    (he : σ*v=t) (ht : |t| ≤ u) :
    σ^2*(R*v^2/D) ≤ R*u^2/δ := by
  have hq := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs,←he] at hq
  calc
    _ = R*(σ*v)^2/D := by ring
    _ ≤ R*u^2/δ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq hr) hp hd

variable {e : Edge} {c D' : Cuts} {v : Values}
variable {a b : Terms} {l r : Params} {w : ℤ} {n : Summary} {d₀ P Q S A B Y : ℝ}

def Bound (e : Edge) (c D : Cuts) (v : Values) (l r : Params) (w : ℤ) (d₀ : ℝ) :=
  ∃ a b, Fits l a ∧ Fits r b ∧ Match a b (sigma d₀ e.d (logRatio c)) w D v

theorem Bound.apply (ht : Bound e c D' v l r w d₀)
    (hs : 0 ≤ sigma d₀ e.d (logRatio c) ∧ sigma d₀ e.d (logRatio c) ≤ 1)
    (hh : (summary l r w).fits n = true)
    (hj : Pass n P Q S A B Y) :
    (∀ i, 0 < D' i) ∧ Coeff e c D' v d₀ P Q S A B Y := by
  obtain ⟨a,b,ha,hb,hw⟩ := ht
  have h := evaluate ha hb hs hh
  obtain ⟨hp,hq,hr,h₁,h₂,h₃,ho,hx,hy⟩ := hj
  have hd₁ := h.first.trans hw.first
  have hd₂ := h.mid.trans hw.mid
  have hd₃ := h.last.trans hw.last
  refine ⟨?_,?_,(scale h₂ hd₂ hq hw.x h.x).trans hx,(scale h₂ hd₂ hq hw.y h.y).trans hy⟩
  · intro i
    fin_cases i
    · exact h₁.trans_le hd₁
    · exact h₂.trans_le hd₂
    exact h₃.trans_le hd₃
  rw [aCost,mul_add]
  exact (add_le_add (scale h₁ hd₁ hp hw.p h.p) (scale h₃ hd₃ hr hw.s h.s)).trans ho

theorem pass1 : Pass n1 0.2355 0.766996 0.25929 20.02 6.52 5.17 := by
  norm_num [Pass,n1,val,D]
theorem pass2 : Pass n2 0.20502 0.709335 0.24381 15.51 5.66 4.29 := by
  norm_num [Pass,n2,val,D]
theorem pass3 : Pass n3 0.19389 0.759414 0.22813 17.17 6.55 4.43 := by
  norm_num [Pass,n3,val,D]
theorem pass4 : Pass n4 0.22063 0.941818 0.27965 33.57 14.24 7.72 := by
  norm_num [Pass,n4,val,D]
theorem pass5 : Pass n5 0.16101 0.916173 0.21731 20.30 10.45 5.19 := by
  norm_num [Pass,n5,val,D]
theorem pass6 : Pass n6 0.15117 0.937637 0.22561 28.76 15.77 6.16 := by
  norm_num [Pass,n6,val,D]

structure Bounds (e : Edge) (c D : Cuts) (v : Values) : Prop where
  one : R₁ e c → Bound e c D v l1 r1 w1 5.8
  two : R₂ e c → Bound e c D v l2 r2 w2 5.8
  three : R₃ e c → Bound e c D v l3 r3 w3 6.1
  four : R₄ e c → Bound e c D v l4 r4 w4 6.4
  five : R₅ e c → Bound e c D v l5 r5 w5 6.4
  six : R₆ e c → Bound e c D v l6 r6 w6 6.75

theorem Bounds.row1 (h : Bounds e c D' v) (hz : R₁ e c) :
    (∀ i, 0 < D' i) ∧ Coeff e c D' v 5.8 0.2355 0.766996 0.25929 20.02 6.52 5.17 := by
  have hs := hz.scales (by norm_num) (by norm_num) (by norm_num)
  exact (h.one hz).apply ⟨hs.pos.le,hs.unit⟩ cert1 pass1

theorem Bounds.row2 (h : Bounds e c D' v) (hz : R₂ e c) :
    (∀ i, 0 < D' i) ∧ Coeff e c D' v 5.8 0.20502 0.709335 0.24381 15.51 5.66 4.29 := by
  have hs := hz.scales (by norm_num) (by norm_num) (by norm_num)
  exact (h.two hz).apply ⟨hs.pos.le,hs.unit⟩ cert2 pass2

theorem Bounds.row3 (h : Bounds e c D' v) (hz : R₃ e c) :
    (∀ i, 0 < D' i) ∧ Coeff e c D' v 6.1 0.19389 0.759414 0.22813 17.17 6.55 4.43 := by
  have hs := hz.scales (by norm_num) (by norm_num) (by norm_num)
  exact (h.three hz).apply ⟨hs.pos.le,hs.unit⟩ cert3 pass3

theorem Bounds.row4 (h : Bounds e c D' v) (hz : R₄ e c) :
    (∀ i, 0 < D' i) ∧ Coeff e c D' v 6.4 0.22063 0.941818 0.27965 33.57 14.24 7.72 := by
  have hs := hz.scales (by norm_num) (by norm_num) (by norm_num)
  exact (h.four hz).apply ⟨hs.pos.le,hs.unit⟩ cert4 pass4

theorem Bounds.row5 (h : Bounds e c D' v) (hz : R₅ e c) :
    (∀ i, 0 < D' i) ∧ Coeff e c D' v 6.4 0.16101 0.916173 0.21731 20.30 10.45 5.19 := by
  have hs := hz.scales (by norm_num) (by norm_num) (by norm_num)
  exact (h.five hz).apply ⟨hs.pos.le,hs.unit⟩ cert5 pass5

theorem Bounds.row6 (h : Bounds e c D' v) (hz : R₆ e c) :
    (∀ i, 0 < D' i) ∧ Coeff e c D' v 6.75 0.15117 0.937637 0.22561 28.76 15.77 6.16 := by
  have hs := hz.scales (by norm_num) (by norm_num) (by norm_num)
  exact (h.six hz).apply ⟨hs.pos.le,hs.unit⟩ cert6 pass6

theorem Bounds.conclude (h : Bounds e c D' v) (he : Physical e) (hc : e.Box c) :
    (∀ i, 0 < D' i) ∧ Coefficients e c D' v := by
  refine ⟨?_,fun hz => (h.row1 hz).2,fun hz => (h.row2 hz).2,fun hz => (h.row3 hz).2,
    fun hz => (h.row4 hz).2,fun hz => (h.row5 hz).2,fun hz => (h.row6 hz).2⟩
  rcases (physical he hc).2.2 with (hz|hz|hz)|(hz|hz|hz)
  · exact (h.row1 hz).1
  · exact (h.row2 hz).1
  · exact (h.row3 hz).1
  · exact (h.row4 hz).1
  · exact (h.row5 hz).1
  · exact (h.row6 hz).1

#print axioms Bounds.conclude
end AppendixE.Odds.Intv
