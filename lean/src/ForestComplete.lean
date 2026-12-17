import Roots
import Singletons
import ShapeChecks
import NeedChecks
import PlaneChecks
import EndChecks
import RegionSound

/-! Every internal node describes a verified subdivision.
At the leaves we use either a certified affine lower bound for the
overlap penalty or the original two-site formula. -/
namespace Forest
open Packed

theorem rectangle (H : SiteFacts) (i : Nat) (hi : i < 65136) : Cells Goal Domains i := by
  have hs := ShapeChecks_ok i hi
  have hr := NeedChecks_ok i hi
  have hc := PlaneChecks_ok i hi
  have he := EndChecks_ok i hi
  rw [endChecks_eq] at he
  rw [onLeaf_eq] at hs hr hc he
  exact region_safe H _ _ hs hr he hc

theorem complete (H : SiteFacts) : Narrow := by
  apply root_cases H
  intro i hi
  by_cases hl : i < 65136
  · exact rectangle H i hl
  have hs := single_ok (i-65136) (Singletons_ok _ (by omega))
  rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hl)] at hs

#print axioms complete
end Forest
