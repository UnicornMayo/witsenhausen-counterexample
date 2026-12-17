import DLabel
import DUnround
import DDraw
import DConsecutive

/-! From the actual rounded path to every center in the localization
theorem. The argument uses the same draw for all pairs. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB AppendixC.Source
set_option maxHeartbeats 1500000
variable {n : ℕ} {g : ℝ → ℝ} {Z : Family g (Fin (n+1))}
  {m : Fin (n+1) → ℝ} {d : Fin (n+1) → ℤ}

/-- The additional exterior statement of the location theorem. -/
def ExteriorLow (g : ℝ → ℝ) :=
  ∀ x y, Consecutive g x y → x ≤ 7.50 → -7.50 ≤ y →
    (7.50 < y → y ≤ 11.85 → risk g y ≤ 0.13) ∧
    (x < -7.50 → -11.85 ≤ x → risk g x ≤ 0.13)

namespace Passing

theorem recover (hc : Centers Z m) (hd : Draw Z m d) :
    Location g ∧ ExteriorLow g := by
  obtain ⟨ha,hb⟩ := endpoints hc hd
  have hs := label_low hc hd
  have hrow (x y : ℝ) (hp : Consecutive g x y) (hx : x ≤ 7.50) (hy : -7.50 ≤ y) :
      Rows x y (risk g x) (risk g y) := by
    obtain ⟨i,j,hij,rfl,rfl⟩ := hc.edge ha hb x y hp hx hy
    exact rows (hc.site i) (hc.site j) (hd.near i) (hd.near j) (hd.edge i j hij)
      (hs _ hp.left) (hs _ hp.right)
  constructor
  · refine ⟨⟨_,ha,hc.centers 0⟩,⟨_,hb,hc.centers (Fin.last n)⟩,?_,?_,?_,?_,hs⟩
    · exact fun x y hp hx hy =>
        (hrow x y hp (by linarith) (by linarith)).zero hx hy
    · exact fun x y hp hx hy =>
        (hrow x y hp (by linarith) (by linarith)).mid hx hy
    · exact fun x y hp hx hy =>
        (hrow x y hp (by linarith) (by linarith)).six hx hy
    exact fun x y hp hx hy => (hrow x y hp hx hy).outer hx hy
  intro x y hp hx hy
  obtain ⟨i,j,hij,rfl,rfl⟩ := hc.edge ha hb x y hp hx hy
  have hi := point (hc.site i) (hd.near i)
  have hj := point (hc.site j) (hd.near j)
  have he := hd.edge i j hij
  constructor
  · intro hl hu
    exact next_label he.forward (hi.upper (by norm_num; linarith) (by norm_num))
      (hj.nonneg (by linarith)) (hj.upper (by norm_num; linarith) (by norm_num))
  intro hl hu
  exact next_label he.flip.forward (hj.flip.upper (by norm_num; linarith) (by norm_num))
    (hi.flip.nonneg (by linarith)) (hi.flip.upper (by norm_num; linarith) (by norm_num))

theorem locate {B : Book (Fin (n+1))} (hg : Estimator g) (hz : StrictMono Z.z)
    (hr : Z.Realizes B) (o : B.Outcome) (ho : ¬ B.Violates 0 (Fin.last n) o) :
    Location g ∧ ExteriorLow g := by
  obtain ⟨m,hc⟩ := centers hg hz
  exact recover hc (draw_all hc hr o ho)

#print axioms locate
end Passing
end AppendixD
