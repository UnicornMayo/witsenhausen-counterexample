import ETrace0
import ETrace1
import ETrace2

/-! Integer tensors representing the original 16 × 16 and 22 × 24
coefficient tables. The preceding kernel calculation proves strict
positivity under each complete error budget, on the full continuum. -/
noncomputable section
namespace AppendixE.Exact

def raw : Face → Raw
  | .inner => raw0
  | .outer => raw1
  | .terminal => raw2

def err : Face → ℕ
  | .inner => err0
  | .outer => err1
  | .terminal => err2

def enclosed (f : Face) (e : Edge) (r : ℝ) :=
  |r-(raw f).val (f.X e.z) e.Y| ≤ (err f:ℝ)/S

theorem strict {f : Face} {e : Edge} (h : f.Valid e) (he : Admissible e) :
    (err f:ℝ)/S + sigma e.z + mu e.z*(e.d-Ref.delta e.z)^2 <
      (raw f).val (f.X e.z) e.Y := by
  cases f with
  | inner => exact certificate0 h he
  | outer => exact certificate1 h he
  | terminal => exact certificate2 h he

theorem comparison {f : Face} {e : Edge} {r : ℝ} (h : f.Valid e) (he : Admissible e)
    (hr : enclosed f e (r/e.density)) :
    e.base + mu e.z*e.density*(e.d-Ref.delta e.z)^2 < r := by
  have hv : sigma e.z + mu e.z*(e.d-Ref.delta e.z)^2 < r/e.density := by
    linarith only [strict h he,(abs_le.mp hr).1]
  have ht := (lt_div_iff₀ e.weight).mp hv
  unfold Edge.base
  linarith only [ht]

#print axioms strict
#print axioms comparison
end AppendixE.Exact
