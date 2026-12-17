import EFitReference

/-! Exact incidence in local coordinates. The log-mass derivative is
an oriented, density-normalized integral. -/
noncomputable section
namespace AppendixE.Fit.Compare
open Real MeasureTheory Set End.Ref Heat
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

structure Charge where
  price : ℝ
  gp : ℝ
  gq : ℝ
  flow : ℝ

def incidence (z p q : ℝ) (a : Input) (η : ℝ) (flip : Bool) : Charge :=
  let j := oriented z flip
  let δ := j.δ a η
  let W := Series.shift (window z p q) j.h j.k
  ⟨pot z flip + correction z p q j a η,
   0.08*((p-z)+R (-z))-δ.val (j.point (p-z)),
   0.04*(q-z)^2-0.16691-0.085*((q-z)-R z)+(j.base.plus δ 1).val (j.point (q-z)),
   (j.derivVec a η).dot W⟩

theorem incidence_eq {d σ : ℝ} (hd : 0 < d) (hσ : σ=1 ∨ σ= -1)
    (z p q L : ℝ) (flip : Bool) :
    incidence z p q (inputs d L σ) (Price.eta d) flip =
      ⟨pot z flip + Price.incident z p q d (σ*L)/γ z,
       gp z p d (σ*L),gq z q d (σ*L),flow z p q d (σ*L)/γ z⟩ := by
  simp only [incidence,oriented_eq,inputs_eq hd hσ,correction_eq,flow_eq,
    point_eq,Vec.plus_at,difference_eq,gp,gq]
  congr 1
  · unfold left;ring
  unfold right
  linarith only [F_eq z q]

def single (z p q d L R : ℝ) : Charge :=
  ⟨(R+Price.incident z p q d L)/γ z,gp z p d L,gq z q d L,flow z p q d L/γ z⟩

theorem inc_left {d : ℝ} (hd : 0 < d) (z p q L : ℝ) (f : Face) :
    incidence z p q (inputs d L 1) (Price.eta d) (flag f) =
      single z p q d L (Price.branchPotential f z) := by
  rw [incidence_eq hd (Or.inl rfl),pot_eq,one_mul,single,add_div]

theorem inc_right {d : ℝ} (hd : 0 < d) (z p q L : ℝ) :
    incidence z p q (inputs d L (-1)) (Price.eta d) true =
      single z p q d (-L) (Price.Vminus z) := by
  rw [incidence_eq hd (Or.inr rfl),pot_true,neg_one_mul,single,add_div]

#print axioms incidence_eq
end AppendixE.Fit.Compare
