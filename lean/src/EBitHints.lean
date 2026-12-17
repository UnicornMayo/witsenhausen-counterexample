import EBitGrid
import EBitFastGrid
import EBitRound
import ELaneBall

/-! Real grid input, output and error comparisons for packed arithmetic. -/
namespace AppendixE.Lane
open Bit Pack Sign Finset

def Format.ofGrid (F : Format) (p : Grid) : Ball :=
  ⟨fastCode (2^(F.w+1)) F.m F.n (W F.m) p,0⟩

def Format.gridOK (F : Format) (p : Grid) : Prop :=
  box F.m F.n p ∧ wt p < cap F.w

instance (F : Format) (p : Grid) : Decidable (F.gridOK p) := by unfold Format.gridOK; infer_instance

end AppendixE.Lane

noncomputable section
namespace AppendixE.Lane
open Bit Pack Sign Finset
set_option maxHeartbeats 2300000

variable {F : Format} {p : Grid} {a : Ball} {x y s : ℝ}

theorem Format.Holds.ofGrid (hp : box F.m F.n p) (hm : wt p < cap F.w) :
    F.Holds x y (F.ofGrid p) (4*surface x y 0 p/F.D) := by
  obtain ⟨t,ht,hu,hw,hv⟩ := embed F.w hp
  rw [←fastCode_eq hp] at hu
  refine ⟨t,ht,hw.trans_lt hm,hu,?_⟩
  have hh : (F.D:ℂ) ≠ 0 := by exact_mod_cast F.dpos.ne'
  rw [hv]
  push_cast
  rw [div_mul_cancel₀ _ hh,sub_self,norm_zero]
  simp [Format.ofGrid]

theorem Format.gridOK.holds (hp : F.gridOK p) :
    F.Holds x y (F.ofGrid p) (4*surface x y 0 p/F.D) :=
  Format.Holds.ofGrid hp.1 hp.2

theorem Format.gridOK.size (hp : F.gridOK p) : F.size (F.ofGrid p) ≤ wt p := by
  obtain ⟨t,_,hu,hw,_⟩ := embed F.w hp.1
  rw [←fastCode_eq hp.1] at hu
  exact (mass_eq (hw.trans_lt hp.2) hu).symm.le.trans hw

theorem Format.Holds.grid_distance (h : F.Holds x y a s) (hp : box F.m F.n p)
    (hm : F.size a + wt p < cap F.w) :
    |s*F.D - 4*surface x y 0 p| ≤ (a.r:ℝ) + norm F.w F.m F.n (a.u-(F.ofGrid p).u) := by
  obtain ⟨t,_,hu,hw,hv⟩ := embed F.w hp
  rw [←fastCode_eq hp] at hu
  obtain ⟨q,_,hq,he,hc⟩ := h
  have hh := (rep_digits (F.w+1) (L F.m F.n) q).sub (rep_digits (F.w+1) _ t)
  have hl : mass (L F.m F.n) q + mass (L F.m F.n) t < (2^F.w:ℤ) :=
    lt_of_le_of_lt (add_le_add (mass_eq hq he).le hw) hm
  have hd := hh.ccompute hl (phase (W F.m) F.m F.n x y) (phase_norm _ _ _ _ _)
  rw [Cval.sub,he,hu] at hd
  change ‖val F.m F.n x y q - val F.m F.n x y t‖ ≤ _ at hd
  rw [hv] at hd
  have hs := dist_triangle ((s:ℂ)*F.D) (val F.m F.n x y q) (4*(surface x y 0 p:ℂ))
  simp only [dist_eq_norm] at hs
  have ht := hs.trans (add_le_add hc hd)
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  push_cast
  simpa only [norm,Format.ofGrid,Int.cast_natCast] using ht

#print axioms Format.Holds.ofGrid
#print axioms Format.gridOK.size
#print axioms Format.Holds.grid_distance
end AppendixE.Lane
