import EFitQuartic

/-! The reference evaluation and its reflected orientation. Input
coefficients are computed from the two neighboring Gaussian moments. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real MeasureTheory Set End.Ref Heat
set_option maxHeartbeats 3200000
set_option maxRecDepth 8200

structure Meta where
  h : ℝ
  k : ℝ
  u : ℝ
  out : Input
  back : Input

def outward (z : ℝ) := inputs (N z-z) (odds z (N z)) 1
def inward (z : ℝ) := inputs (z- -N (-z)) (odds (-N (-z)) z) (-1)
def raw (z : ℝ) : Meta :=
  let m := full z
  let h := m 1/m 0
  let f := outward z
  let a := inward z
  let k := 0.04/(1.04+f.α+a.α)
  ⟨h,k,(m 2/m 0-h^2)*k^2,f,a⟩

def Meta.flip (a : Meta) : Meta := ⟨-a.h,a.k,a.u,a.back,a.out⟩
def trueSide (z : ℝ) := truth (N z-z) (L z)
def data (z : ℝ) : Meta := ⟨b z-z,k z,u z,trueSide z,trueSide (-z)⟩

theorem outward_eq (z : ℝ) : outward z=trueSide z := by
  rw [outward,inputs_eq (by linarith only [gap_lower z]) (Or.inl rfl),one_mul,odds_eq]
  rfl
theorem inward_eq (z : ℝ) : inward z=trueSide (-z) := by
  rw [inward,inputs_eq (by linarith only [gap_lower (-z)]) (Or.inr rfl),neg_one_mul,odds_mirror,
    show z- -N (-z)=N (-z)- -z by ring]
  rfl
theorem successor_eq (z : ℝ) : inward (N z) = inputs (N z-z) (odds z (N z)) (-1) := by
  rw [inward,reflected,neg_neg]

theorem raw_eq (z : ℝ) : raw z=data z := by
  simp only [raw,outward_eq,inward_eq,full_mean,data]
  change Meta.mk _ (k z) ((full z 2/full z 0-(b z-z)^2)*k z^2) _ _ = _
  rw [full_u]

theorem flip_eq (z : ℝ) : (data z).flip=data (-z) := by
  simp only [Meta.flip,data,neg_neg,neg_b,neg_u,End.Ref.k,neg_stiffness]
  congr 1;ring

namespace Meta
variable (m : Meta)
def p₀ := vec m.u m.out.a 0.82 (-1.64*m.u) m.out.β 1 0
def m₀ := vec m.u m.back.a 0.82 (-1.64*m.u) (-m.back.β) 1 0
def base := (m.p₀.plus m.m₀ 1).quadratic (1.04+m.out.α+m.back.α)
def δ (a : Input) (η : ℝ) :=
  (vec m.u a.a η (a.α-m.out.α-2*η*m.u) a.β 0.625 a.c).plus m.p₀ (-1)
def derivVec (a : Input) (η : ℝ) :=
  slope m.u (a.α-m.out.α-2*η*m.u) a.β a.α' a.β' a.c'

def point (x : ℝ) := m.k * (x-m.h)
def cost (M : Moments) := m.base.dot (Series.shift M m.h m.k)+0.04*M 2-0.16691*M 0
end Meta

theorem point_eq (z x : ℝ) : (data z).point (x-z)=v z x := by
  simp only [Meta.point,data,v];ring

theorem p_eq (z x : ℝ) : (data z).p₀.val (v z x)=w z x := by
  unfold Meta.p₀;rw [nominal_at];rfl
theorem m_eq (z x : ℝ) : (data z).m₀.val (v z x)=w (-z) (-x) := by
  unfold Meta.m₀;rw [nominal_at,neg_w];rfl

theorem F_eq (z x : ℝ) :
    (data z).base.val (v z x)+0.04*(x-z)^2-0.16691=F z x := by
  rw [Meta.base,Vec.minus_at,Vec.plus_at,p_eq,m_eq,F]
  change _ -stiffness z*_+_ - _ = _
  ring

theorem difference_eq (z d L x : ℝ) :
    ((data z).δ (truth d L) (Price.eta d)).val (v z x)=Price.difference z d L x := by
  rw [Meta.δ,Vec.plus_at,p_eq,active_at,Odds.Arc.active_eq]
  simp only [data,trueSide,truth,Odds.Arc.active,Odds.Arc.W,Odds.Arc.χ,alpha]
  ring

theorem jet_eq (z d L x : ℝ) :
    ((data z).derivVec (truth d L) (Price.eta d)).val (v z x)=jet z d L x :=
  slope_at _ _ _ _

#print axioms raw_eq
#print axioms jet_eq
end AppendixE.Fit.Compare
