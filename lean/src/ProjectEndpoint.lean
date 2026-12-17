import ProjectEndpointBase
import ProjectVerified

/-! One kernel test certifies all labels at all positions in an endpoint
interval, for all three Bellman comparisons at once. The position and
label bounds are inclusive. -/
namespace Project
open Packed
theorem endpoint_ok {a b n0 n1 h x0 x1 : Nat} {α q1 q2 q3 L1 L2 L3 : Int}
    (hc : endpoint a b n0 n1 h x0 x1 α q1 q2 q3 L1 L2 L3 = true)
    {i n : Nat} (ha : a ≤ i) (hb : i ≤ b) (hl : n0 ≤ n) (hr : n ≤ n1) :
    x0 ≤ weightV i n ∧ weightV i n ≤ x1 ∧
    L1 ≤ localV i n h + α*weightV i n + q1*i ∧
    L2 ≤ localV i n h + α*weightV i n - demandV i n + q2*i ∧
    L3 ≤ localV i n h + α*weightV i n + q3*i :=
  endpoint_of (fun hi hn hh => cache_lt hi hn hh) hc ha hb hl hr

#print axioms endpoint_ok
end Project
