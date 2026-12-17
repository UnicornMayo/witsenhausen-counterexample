import ELaneBall
import EHCModel

/-! Constant packets for real scalar enclosures, including the
zero-error case and any signed rational. -/
namespace AppendixE.Lane
open Pack Bit Finset Series.Numeric
set_option maxHeartbeats 2600000
set_option maxRecDepth 8400

def Format.constant (F : Format) (m r : ℤ) : Ball :=
  ⟨shift F.w F.m F.n m,r⟩

def Format.enclosure (F : Format) (a : R) : Ball :=
  F.constant (a.midpoint F.D) (a.radius F.D)

noncomputable section
variable {F : Format} {x y s : ℝ} {m r : ℤ}

theorem Format.Holds.constant (hm : |m| < cap F.w)
    (hs : |s*(F.D:ℝ)-m| ≤ (r:ℝ)) : F.Holds x y (F.constant m r) s := by
  let o := origin F.m F.n
  let p := fun i : ℕ => if o=i then m else 0
  have hw : F.m < W F.m := by unfold W;omega
  have hp : 0 < W F.m := by omega
  have ha : o % W F.m = F.m := by
    rw [show o=F.m+W F.m*F.n from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]
  have hb : o / W F.m = F.n := by
    rw [show o=F.m+W F.m*F.n from rfl,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hw,zero_add]
  have hi : o < L F.m F.n := origin_lt _ _
  refine ⟨p,?_,?_,?_,?_⟩
  · intro i _ he
    have h : o=i := by by_contra hn; simp [p,hn] at he
    rw [←h,ha,hb]
    omega
  · simpa only [mass,p,apply_ite (abs : ℤ → ℤ),abs_zero,sum_ite_eq,mem_range,
      ite_eq_left hi] using hm
  · change spack _ _ _ = shift _ _ _ _
    simp [spack,p,ite_mul,hi,shift,radix,o]
  have hv : val F.m F.n x y p = (m:ℂ) := by
    have hh : phase (W F.m) F.m F.n x y o = 1 := by simp [phase,ha,hb]
    simp [val,Cval.lin,p,ite_mul,hi,hh]
  rw [hv,←Complex.ofReal_intCast,←Complex.ofReal_intCast,←Complex.ofReal_mul,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hs

theorem Format.Holds.exact (hm : |m| < cap F.w) :
    F.Holds x y (F.constant m 0) ((m:ℝ)/F.D) := by
  have hd : (F.D:ℝ) ≠ 0 := by exact_mod_cast F.dpos.ne'
  exact constant hm (by rw [div_mul_cancel₀ _ hd,sub_self,abs_zero,Int.cast_zero])

theorem Format.Holds.dyadic (hm : |m| < cap F.w) :
    F.Holds x y (F.constant m 0) ((m:ℝ)/2^F.k) := by
  simpa only [Format.D,Int.cast_pow,Int.cast_ofNat] using
    (Format.Holds.exact (x:=x) (y:=y) hm)

theorem Format.Holds.whole {u : ℤ} (hm : |u*F.D| < cap F.w) :
    F.Holds x y (F.constant (u*F.D) 0) (u:ℝ) := by
  exact constant hm (by rw [Int.cast_mul,sub_self,abs_zero,Int.cast_zero])

theorem Format.Holds.rational {u v : ℤ} (hv : 0 < v) (hm : |m| < cap F.w)
    (h : |u*F.D-m*v| ≤ r*v) :
    F.Holds x y (F.constant m r) ((u:ℝ)/v) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  apply constant hm
  rw [show (u:ℝ)/v*F.D-m=(u*F.D-m*v)/v by field_simp,
    abs_div,abs_of_pos hv',div_le_iff₀ hv']
  exact_mod_cast h

theorem Format.Holds.enclosure {a : R} (h : Hit a s)
    (hm : |a.midpoint F.D| < cap F.w) :
    F.Holds x y (F.enclosure a) s :=
  constant hm (h.weighted F.dpos (a.radius_valid F.D))

#print axioms Format.Holds.exact
#print axioms Format.Holds.rational
#print axioms Format.Holds.enclosure
end
end AppendixE.Lane
