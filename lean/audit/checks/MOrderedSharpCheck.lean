import MOrderedSharp
open MainPaper.Ordered
example {u m v x h y : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hx : 0 < m → x ≤ h ∧ h ≤ y) :
    0 ≤ form u m v x h y ∧ form u m v x h y ≤ u*v*(y-x)^2/(u+v+2*m) :=
  form_bounds hu hm hv hx
example (u v x h y : ℝ) : form u 0 v x h y = u*v*(y-x)^2/(u+v+2*0) :=
  form_zero u v x h y
example {u m v x y : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hv : 0 ≤ v) (hxy : x ≤ y) :
    ∃ h, x ≤ h ∧ h ≤ y ∧ form u m v x h y = u*v*(y-x)^2/(u+v+2*m) :=
  form_sharp hu hm hv hxy
#print axioms form_split
#print axioms form_bounds
#print axioms form_sharp
