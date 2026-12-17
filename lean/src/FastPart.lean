import PackedCut
import MassGrid

/-! Exact source costs for the short and intermediate separation ranges. -/
namespace Packed
open Grid AppendixC.Source.Split
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

def fastPart (i n j m k : Nat) : Int :=
  if 18*((k:Int)+1) > radius n + radius m + 200 then
    rightV i n + rightV j m - Grid.empty
  else
    let base := high * (massV i + massV j - total)
    if k ≥ 160 then base - discV i n - discV j m
    else
      let t := fastCut i n j m k
      base - shortDisc i n (min t 320) - shortDisc j m (min (4*k-t-1) 320)

lemma massV_eq (a : Grid.V) : massV a.1.val = (make data).mass a := by
  rw [data_mass,mass_correct _ (by omega)]

theorem fastPart_eq
    (hr : ∀ a : Grid.V, rightV a.1.val a.2.val = Grid.right (Grid.make data) a)
    (hd : ∀ a : Grid.V, discV a.1.val a.2.val = ((Grid.arm data a.1.val a.2.val).disc[320]?.getD 0))
    (a b : Grid.V) (h : 72 ≤ Grid.sep a b) (_hu : Grid.sep a b < 200) :
    fastPart a.1.val a.2.val b.1.val b.2.val (Grid.sep a b) = Grid.part (Grid.make data) a b := by
  rw [fastPart,Grid.part,dataV,dataV,Grid.source,arm_radius,arm_radius]
  by_cases hl : 18*((Grid.sep a b : Int)+1) > radius a.2.val + radius b.2.val + 200
  · rw [ite_eq_left hl,ite_eq_left hl,hr a,hr b,Grid.right,Grid.right,dataV,dataV,Grid.empty]
    ring
  simp only [ite_eq_right hl,massV_eq a,massV_eq b]
  by_cases hs : Grid.sep a b ≥ 160
  · simp only [ite_eq_left hs,hd a,hd b,min_self]
  simp only [ite_eq_right hs,shortDisc_eq a.1 a.2 (min_le_right _ _),
    shortDisc_eq b.1 b.2 (min_le_right _ _),cut_correct a.1.val b.1.val a.2 b.2 h (by omega)]

#print axioms fastPart_eq
end Packed
