import EHCModel
import EFitLoopFinish

/-! Interface for a model of the heat recurrence. The six output
coordinates may be computed in different target scales. -/
noncomputable section
namespace AppendixE.Series.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

open Fit Fit.Loop

variable {α : Type*} {C : Relation α} {a : Arg} {t : List R}
    {p q r s : ℕ → α} {k : ℕ} {d L : ℝ} {A B u v : α}
    {caps : Caps} {c err : ℚ}

theorem Arg.Verified.heat (h : a.Verified t) (hk : k < 6)
    (tr : Trace C A B p 76) (hd : 0 < d)
    (hx : C A ((val a.l-L)/val a.d)) (hy : C B ((d/val a.d)^2-1))
    (hb : caps.Valid C A B p 76) (he : caps.Heat 76 k c err)
    (h₀ : C (s 0) 0)
    (hc : ∀ i ≤ 76, ∀ z, Hit (rowValue t (i+k)) z → C (q i) z)
    (hm : ∀ i ≤ 76, Binary C (p i) (q i) (r i) (· * ·))
    (ha : ∀ i ≤ 76, Binary C (s i) (r i) (s (i+1)) (· + ·))
    (hw : Widen C (s 77) u err)
    (hs : Unary C u v (· / (val a.d)^(k+1))) :
    C v (Series.heat d L k) :=
  tr.heat h.1 hd hx hy hb he (h.fold hk h₀ hc hm ha) hw hs

theorem Arg.Verified.scalar (h : a.Verified t) (hk : k < 6) (i : ℕ) (hi : i ≤ 76)
    {S : ℤ} (hS : 0 < S) (x y : ℝ) :
    Ball.Holds S [[(rowValue t (i+k)).midpoint S]] ((rowValue t (i+k)).radius S) x y
      (Series.center (val a.d) (val a.l) (i+k)) :=
  (h.2 _ (by omega)).scalar hS x y

#print axioms Arg.Verified.heat
#print axioms Arg.Verified.scalar
end AppendixE.Series.Numeric
