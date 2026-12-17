import EFitSemantic

/-! Form of the remaining analytic estimate on the unit square in
the exact coordinates of comparison(). The slope polynomials are
fixed witnesses. No consistency test of their construction is needed. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real Set Price End.Ref
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

def sourceMean (f : Face) (x : ℝ) := (f.lo+f.hi)/2+(f.hi-f.lo)*x/2
def lower (f : Face) (z : ℝ) :=
  if f=.inner then (5.8:ℝ) else 5.8+0.6*z*(z-10)/119
def distance (f : Face) (z y : ℝ) :=
  let rad := (8.26-lower f z)/2
  (8.26-rad)+rad*y
def edge (f : Face) (x y : ℝ) : Edge :=
  let z := sourceMean f x
  ⟨0,0,0,z,z+distance f z y⟩
def slopeValue (f : Face) (x y : ℝ) :=
  if f=.inner then slopeValue0 x y else slopeValue1 x y
def triple (f : Face) (x y : ℝ) : Cuts :=
  let e := edge f x y
  let gap := e.d-R e.z-R (-e.w)
  let q := R e.z+gap/2-2.25*(slopeValue f x y-f.rate)
  ![e.z-R (-e.z),e.z+q,e.w+R e.w]

def pointwise (f : Face) (x y : ℝ) :=
  let e := edge f x y
  let a := triple f x y
  let g := (evaluate e f a).g
  (column0 f).covers x y (a 0*g 0) ∧
  (column1 f).covers x y (a 1*g 1) ∧
  |score e f a-(Exact.raw f).val x y| ≤ (Exact.err f:ℝ)/Exact.S

def Squares := ∀ f : Face, ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1, pointwise f x y

variable {e : Edge} {f : Face}

theorem mean_eq (f : Face) (z : ℝ) : sourceMean f (f.X z) = z := by
  cases f <;> norm_num [sourceMean,Face.X,Face.lo,Face.hi] <;> ring

theorem floor_eq (hf : f.Valid e) : lower f e.z = e.floor := by
  unfold lower Edge.floor
  cases f
  · have h : e.z ≤ 0 := hf.2
    rw [max_eq_right h];simp
  · have h : 0 ≤ e.z := hf.1
    rw [max_eq_left h];simp
  have h : 0 ≤ e.z := hf.1
  rw [max_eq_left h];simp

theorem edge_eq (he : Admissible e) (hf : f.Valid e) :
    edge f (f.X e.z) e.Y = ⟨0,0,0,e.z,e.w⟩ := by
  have hs : 8.26-e.width=e.center := by rw [Edge.width,Edge.center];ring
  have hd : distance f e.z e.Y=e.d := by
    rw [distance,floor_eq hf]
    change (8.26-e.width)+e.width*e.Y=e.d
    rw [hs,Edge.Y,mul_div_cancel₀ _ he.width.ne',add_sub_cancel]
  simp only [edge,mean_eq,hd,Edge.d,add_sub_cancel]

theorem triple_eq (he : Admissible e) (hf : f.Valid e) :
    triple f (f.X e.z) e.Y = cuts e f := by
  simp only [triple,edge_eq he hf];rfl

theorem pointwise_eq (he : Admissible e) (hf : f.Valid e) :
    pointwise f (f.X e.z) e.Y ↔ Scalars e f := by
  simp only [pointwise,triple_eq he hf,edge_eq he hf];rfl

theorem tables (h : Squares) : Tables :=
  fun _ he _ hf => (pointwise_eq he.1 hf).mp (h _ _ (Face.domain hf) _ he.1.band)

theorem fitTables (h : Squares) : Price.FitTables := tables_iff.mp (tables h)
theorem exact (h : Squares) : Enclosures witness := enclosure (tables h)

#print axioms pointwise_eq
#print axioms fitTables
#print axioms exact
end AppendixE.Fit.Compare
