import EFitLaneEngine

/-! Final integer test. At scale 2^92 the output table is used
as-is. Higher internal precision simply shifts every comparison.
The tolerance is the one in EUnit. -/
noncomputable section
namespace AppendixE.Lane
open Sign Fit.Code
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def Format.factor90 (F : Format) : ℤ := 2^(F.k-92)
def Format.rawGrid (F : Format) (f : Face) :=
  Fit.Ball.scale F.factor90 (Exact.raw f).rows
def Format.priceDebit (F : Format) := 4*F.factor90*495176015714152109959

def Report.check (r : Report) (F : Format) (f : Face) : Bool :=
  decide (92 ≤ F.k) && F.check r.first (3*F.D/50) &&
    F.check r.middle (13*F.D/100) && F.near r.cost (F.rawGrid f) F.priceDebit

variable {F : Format} {x y u : ℝ} {a : Model} {s : Special} {f : Face} {r : Report}
theorem Format.factor90_pos (F : Format) : 0 < F.factor90 := by unfold factor90;positivity

theorem Format.align (h : 92 ≤ F.k) : F.D = 4*F.factor90*(Exact.S:ℤ) := by
  unfold Format.D Format.factor90 Exact.S
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm (4:ℤ),mul_assoc,
    show (4:ℤ)*2^90=2^92 by decide,←pow_add,Nat.sub_add_cancel h]

theorem Format.Valid.fraction {m k : ℤ} (ha : F.Valid x y a u) (hk : 0 < k)
    (hc : F.check a (m*F.D/k)) : |u| ≤ (m:ℝ)/k := by
  have hd : (0:ℝ)<F.D := by exact_mod_cast F.dpos
  have hq : (0:ℝ)<k := by exact_mod_cast hk
  apply (ha.bound hc).trans
  rw [div_le_div_iff₀ hd hq]
  exact_mod_cast Int.ediv_mul_le (m*F.D) hk.ne'

theorem Format.Valid.raw {f : Face} (ha : F.Valid x y a u) (hk : 92 ≤ F.k)
    (hc : F.near a (F.rawGrid f) F.priceDebit) :
    |u-(Exact.raw f).val x y| ≤ tolerance := by
  have hh := ha.near hc
  rw [Format.rawGrid,Fit.Ball.surface_scale,Format.priceDebit,Format.align hk] at hh
  push_cast at hh
  have hl : (0:ℝ)<F.factor90 := by exact_mod_cast F.factor90_pos
  have hs : (0:ℝ)<Exact.S := by unfold Exact.S;positivity
  rw [Exact.Raw.val,tolerance,le_div_iff₀ hs,←abs_of_pos hs,←abs_mul,abs_of_pos hs,
    sub_mul,div_mul_cancel₀ _ hs.ne']
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<4*F.factor90)
  rw [←abs_of_pos (by positivity : (0:ℝ)<4*F.factor90),←abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<4*F.factor90)]
  have eq : 4*(F.factor90:ℝ)*(u*Exact.S-surface x y 0 (Exact.raw f).rows) =
      u*(4*F.factor90*Exact.S)-4*((F.factor90:ℝ)*surface x y 0 (Exact.raw f).rows) := by ring
  rw [eq]
  exact hh

theorem Report.fits (h : r.Valid F f x y) (hc : r.check F f) :
    Fit.Compare.Fits tolerance f x y := by
  simp only [Report.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h₀ := h.1.fraction (by norm_num) hc.1.1.2
  have h₁ := h.2.1.fraction (by norm_num) hc.1.2
  have h₂ := h.2.2.raw hc.1.1.1 hc.2
  refine ⟨h₀.trans (by norm_num),h₁.trans (by norm_num),?_⟩
  exact Fit.Ball.Close.lower h₂

def ChartChecks (F : Face → Format) (g : Face → Guides) (s : Face → Special) :=
  [Face.inner,.outer,.terminal].all fun f => ((F f).report (g f) (s f) f).check (F f) f

theorem finish {F : Face → Format} {g : Face → Guides} {s : Face → Special}
    (hs : ∀ f x, x ∈ Fit.Ball.unit → ∀ y, y ∈ Fit.Ball.unit → (s f).Safe (F f) x y)
    (hc : ChartChecks F g s) : GaussianComparison := by
  intro f x hx y hy
  exact Report.fits ((F f).report_valid hx hy (hs f x hx y hy) (g f) f)
    (List.all_eq_true.mp hc f (by cases f <;> simp))

#print axioms Report.fits
#print axioms finish
end AppendixE.Lane
