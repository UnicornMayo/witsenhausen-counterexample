import FPostRapid

/-! One-dimensional integration by parts with the logarithmic derivative
of a density. This applies both to a single translated Gaussian and to the
whole finite mixture. All integrability and boundary conditions are proved
from continuity and decay. -/
noncomputable section
namespace AppendixF.Post
open MeasureTheory Filter Topology AppendixA AppendixE.Fit
set_option maxHeartbeats 1300000

def E (w f : ℝ → ℝ) : ℝ := ∫ x, w x * f x

variable {w b h k : ℝ → ℝ}

theorem E_add (cw : Continuous w) (fw : Rapid w) (hh : Good h) (hk : Good k) :
    E w (fun y => h y + k y) = E w h + E w k := by
  unfold E
  simp only [mul_add]
  exact integral_add (hh.int cw fw) (hk.int cw fw)

theorem E_sub (cw : Continuous w) (fw : Rapid w) (hh : Good h) (hk : Good k) :
    E w (fun y => h y - k y) = E w h - E w k := by
  unfold E
  simp only [mul_sub]
  exact integral_sub (hh.int cw fw) (hk.int cw fw)

theorem E_mul (a : ℝ) (w h : ℝ → ℝ) :
    E w (fun y => a * h y) = a * E w h := by
  unfold E
  simp only [mul_left_comm _ a]
  exact integral_const_mul a _

theorem E_mono (cw : Continuous w) (fw : Rapid w) (hw : ∀ y, 0 ≤ w y)
    (hh : Good h) (hk : Good k) (hle : ∀ y, h y ≤ k y) : E w h ≤ E w k :=
  integral_mono (hh.int cw fw) (hk.int cw fw) fun y =>
    mul_le_mul_of_nonneg_left (hle y) (hw y)

theorem flux_zero (fw : Rapid w)
    (dw : ∀ y, HasDerivAt w (-(y - b y)*w y) y) (hb : Nice b) (hh : Nice h) :
    E w (fun y => (deriv h y)^2 + (1 - deriv b y)*h y^2 -
        ((y - b y)*h y - deriv h y)^2) = 0 := by
  let H := fun y => w y * ((y - b y)*h y^2)
  let Q := fun y => (deriv h y)^2 + (1 - deriv b y)*h y^2 -
        ((y - b y)*h y - deriv h y)^2
  have cq : Good Q :=
    ((hh.der.pow 2).add (((Good.const 1).sub hb.der).mul (hh.toGood.pow 2))).sub
      ((((Good.id.sub hb.toGood).mul hh.toGood).sub hh.der).pow 2)
  have dH (y : ℝ) : HasDerivAt H (w y * Q y) y := by
    have h1 := (hasDerivAt_id' y).sub (hb.diff y).hasDerivAt
    apply ((dw y).fun_mul (h1.fun_mul ((hh.diff y).hasDerivAt.fun_pow 2))).congr_deriv
    simp only [Q,Pi.sub_apply]
    ring
  have hlim : Tendsto H (cocompact ℝ) (𝓝 0) :=
    (((Good.id.sub hb.toGood).mul (hh.toGood.pow 2)).growth w fw).flat.vanish
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun y => (dw y).continuousAt
  exact (integral_of_hasDerivAt_of_tendsto dH (cq.int cw fw)
    (hlim.mono_left atBot_le_cocompact) (hlim.mono_left atTop_le_cocompact)).trans
    (sub_zero _)

theorem nice_const (r : ℝ) : Nice (fun _ => r) := by
  refine ⟨Good.const r,differentiable_const _,?_⟩
  rw [deriv_const']
  exact Good.const 0

theorem atom_identity (r : ℝ) (hh : Nice h) :
    E (fun y => phi (y-r)) (fun y => (deriv h y)^2 + h y^2 -
        ((y-r)*h y - deriv h y)^2) = 0 := by
  simpa only [deriv_const',sub_zero,one_mul] using
    flux_zero (Rapid.shift r) (shift_dphi r) (nice_const r) hh

variable {ι : Type*} [Fintype ι] [Nonempty ι] (m s : ι → ℝ) (hm : ∀ i, 0 < m i)
include hm

theorem E_T {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) :
    E (p m s) (T m s f) = ∑ i, m i * E (fun y => phi (y - s i)) (f i) := by
  unfold E
  simp only [T_mul m s hm, mul_assoc]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    ((hf i).int (shift_cont (s i)) (Rapid.shift (s i))).const_mul (m i))]
  simp only [integral_const_mul]

theorem mix_identity {f : ι → ℝ → ℝ} (hf : ∀ i, Nice (f i)) :
    E (p m s) (fun y => (deriv (T m s f) y)^2 + (1-deriv (g m s) y)*T m s f y^2 -
        T m s (C s f) y^2) = 0 := by
  have h := flux_zero (p_flat m s) (dp m s hm) (g_nice m s hm) (T_nice m s hm hf)
  have eq (x : ℝ) : (x - g m s x)*T m s f x - deriv (T m s f) x = T m s (C s f) x := by
    rw [(dT m s hm f x (fun i => (hf i).diff x)).deriv,sub_sub_cancel]
  simp only [eq] at h
  exact h

#print axioms mix_identity
#print axioms E_T
#print axioms atom_identity
end AppendixF.Post
