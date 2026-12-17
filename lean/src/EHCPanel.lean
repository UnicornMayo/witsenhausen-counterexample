import EHCSource
import ELaneMoment
import EBitInverse

/-! Certified local heat tables. Each row accepts every gap and
log ratio within the specified errors, uniformly over both variables.
The upstream proof can use the same packed distance test to apply it. -/
noncomputable section
namespace AppendixE.Lane.Chart
open Sign
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

structure Tube where
  grid : Grid
  rad : ℤ

def Tube.model (t : Tube) (F : Format) : Model :=
  Format.extend (F.hint t.grid) t.rad

def Tube.In (t : Tube) (F : Format) (x y s : ℝ) :=
  |s*F.D-4*surface x y 0 t.grid| ≤ (t.rad:ℝ)

def Tube.test (t : Tube) (F : Format) (a : Model) :=
  F.near a t.grid t.rad

variable {x y d l s : ℝ} {F : Format} {k : ℕ} {a b : Model} {t : Tube}

theorem Tube.In.valid (h : t.In F x y s) :
    F.Valid x y (t.model F) s := by
  apply (Format.Valid.hint t.grid).extend
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  rw [←abs_of_pos hd, ←abs_mul,sub_mul, Format.gridReal,div_mul_cancel₀ _ hd.ne']
  exact h

theorem Tube.checked (ha : F.Valid x y a s) (ht : t.test F a) : t.In F x y s := ha.near ht

structure Panel where
  F : Format
  j : ℕ
  gap : Tube
  logRatio : Tube
  out : ℕ → Tube

def Panel.eval (p : Panel) (k : ℕ) :=
  p.F.heatAt p.j k (p.gap.model p.F) (p.logRatio.model p.F)
def Panel.test (p : Panel) : Bool :=
  (List.range 6).all fun i => (p.out i).test p.F (p.eval i)

variable {p : Panel}

theorem Panel.sound (h : p.test)
    (hd : p.gap.In p.F x y d) (hl : p.logRatio.In p.F x y l) (hk : k < 6) :
    (p.out k).In p.F x y (Series.heat d l k) :=
  Tube.checked (hd.valid.heatAt hl.valid _ _) (List.all_eq_true.mp h k (List.mem_range.mpr hk))

theorem Panel.apply (h : p.test) (hd : p.F.Valid x y a d) (hl : p.F.Valid x y b l)
    (ht : p.gap.test p.F a) (hu : p.logRatio.test p.F b) (hk : k < 6) :
    p.F.Valid x y ((p.out k).model p.F) (Series.heat d l k) :=
  (sound h (Tube.checked hd ht) (Tube.checked hl hu) hk).valid

#print axioms Panel.sound
#print axioms Panel.apply
end AppendixE.Lane.Chart
