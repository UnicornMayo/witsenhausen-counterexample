import ERecords
import EExpansion

/-! Domains of the two polynomial enclosures. The two faces at zero
have different potentials and are deliberately kept separate. -/
noncomputable section
namespace AppendixE
open AppendixD Ref Space Set
set_option maxHeartbeats 1300000

def Edge.floor (e : Edge) := 5.8 + 0.6*max e.z 0*(e.z-10)/119
def Edge.center (e : Edge) := (8.26+e.floor)/2
def Edge.width (e : Edge) := (8.26-e.floor)/2
def Edge.Y (e : Edge) := (e.d-e.center)/e.width
def Edge.t (e : Edge) := (delta e.z-e.center)/e.width

theorem affine_unit {x a b : ℝ} (h : x ∈ Icc a b) (hab : a < b) :
    (x-(b+a)/2)/((b-a)/2) ∈ Icc (-1) 1 := by
  have ht : 0 < (b-a)/2 := by linarith
  exact ⟨(le_div_iff₀ ht).mpr (by linarith [h.1]),(div_le_iff₀ ht).mpr (by linarith [h.2])⟩

inductive Face where
  | inner
  | outer
  | terminal
  deriving DecidableEq

def Face.lo : Face → ℝ
  | inner => -3.75
  | _ => 0
def Face.hi : Face → ℝ
  | inner => 0
  | _ => 17
def Face.n : Face → ℕ
  | inner => 12
  | _ => 18
def Face.rate : Face → ℝ
  | terminal => 0.014
  | _ => 0
def Face.X (b : Face) (z : ℝ) := (z-(b.hi+b.lo)/2)/((b.hi-b.lo)/2)
def Face.Valid (b : Face) (e : Edge) := e.z ∈ Icc b.lo b.hi
def Admissible (e : Edge) := Bounds e.p e.q e.s e.z e.w

variable {e : Edge} {b : Face} {x : ℝ}

theorem Face.domain (h : b.Valid e) : b.X e.z ∈ Icc (-1) 1 :=
  affine_unit h (by cases b <;> norm_num [lo,hi])

theorem Admissible.within (he : Admissible e) : Within e := boundsWithin he

theorem Admissible.width (he : Admissible e) : 0 < e.width :=
  half_pos (sub_pos.mpr (lt_of_le_of_lt he.test_band he.upper))

theorem Admissible.band (he : Admissible e) : e.Y ∈ Icc (-1) 1 :=
  affine_unit (a:=e.floor) (b:=8.26) ⟨he.test_band,he.upper.le⟩ (he.test_band.trans_lt he.upper)

theorem Admissible.scale (he : Admissible e) : e.d-delta e.z = e.width*(e.Y-e.t) := by
  rw [Edge.Y,Edge.t,← sub_div,mul_div_cancel₀ _ he.width.ne']
  ring

def Face.Enclosed (b : Face) (e : Edge) (x : ℝ) :=
  ∃ p err, Nonempty (Cheb.Table p e.t e.width err (sigma e.z) (mu e.z) b.n) ∧
    |x-Cheb.value p (b.n+2) e.Y| ≤ err

theorem Admissible.comparison (he : Admissible e) (hp : b.Enclosed e (x/e.density)) :
    e.base + mu e.z*e.density*(e.d-delta e.z)^2 < x := by
  obtain ⟨p,err,⟨ht⟩,hh⟩ := hp
  have hu := (lt_div_iff₀ e.weight).mp (Cheb.certify he.band ht he.scale hh)
  unfold Edge.base
  linarith only [hu]

#print axioms Admissible.comparison
end AppendixE
