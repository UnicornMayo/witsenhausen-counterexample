import EEndDebit
noncomputable section
namespace AppendixE.End
open Real Set Filter Topology
set_option maxHeartbeats 1100000

variable {G γ : ℝ → ℝ}
def quantile (G : ℝ → ℝ) := Function.invFun G

theorem Cdf.inv (h : Cdf G γ) (x : ℝ) : quantile G (G x) = x :=
  Function.leftInverse_invFun h.strict.injective x

theorem Cdf.has_mass (h : Cdf G γ) {a b y : ℝ} (hy : y ∈ uIcc (G a) (G b)) :
    G (quantile G y) = y ∧ quantile G y ∈ uIcc a b := by
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun x => (h.derivative x).continuousAt
  obtain ⟨x,hx,rfl⟩ := intermediate_value_uIcc hc.continuousOn hy
  rw [h.inv]
  exact ⟨rfl,hx⟩

theorem Cdf.inv_deriv (h : Cdf G γ) {y : ℝ} (hy : G (quantile G y) = y) :
    HasDerivAt (quantile G) (γ (quantile G y))⁻¹ y := by
  have nb (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ z in 𝓝 y, z ∈ Ioo (G (quantile G y - ε)) (G (quantile G y + ε)) :=
    Ioo_mem_nhds ((h.strict (sub_lt_self (quantile G y) he)).trans_eq hy)
      (hy.symm.trans_lt (h.strict (lt_add_of_pos_right (quantile G y) he)))
  have hr : ∀ᶠ z in 𝓝 y, G (quantile G z) = z := by
    filter_upwards [nb 1 zero_lt_one] with z hz
    exact (h.has_mass (mem_uIcc_of_le hz.1.le hz.2.le)).1
  have hc : ContinuousAt (quantile G) y := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [nb ε he,hr] with z hz hzr
    rw [Real.dist_eq,abs_lt]
    have hl := h.strict.lt_iff_lt.mp (hz.1.trans_eq hzr.symm)
    have hu := h.strict.lt_iff_lt.mp (hzr.trans_lt hz.2)
    constructor <;> linarith
  exact (h.derivative _).of_local_left_inverse hc (h.pos _).ne' hr

def coord (G : ℝ → ℝ) (a b t : ℝ) := G a+t*(G b-G a)

theorem coord_has (G : ℝ → ℝ) (a b t : ℝ) :
    HasDerivAt (coord G a b) (G b-G a) t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (G b-G a)).const_add (G a))

theorem coord_between (G : ℝ → ℝ) (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    coord G a b t ∈ uIcc (G a) (G b) := by
  unfold coord
  rcases le_total (G a) (G b) with hab|hab
  · rw [uIcc_of_le hab]
    constructor <;> nlinarith [ht.1,ht.2]
  rw [uIcc_of_ge hab]
  constructor <;> nlinarith [ht.1,ht.2]

def cut (G : ℝ → ℝ) (a b t : ℝ) := quantile G (coord G a b t)

theorem Cdf.cut_has (h : Cdf G γ) (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (cut G a b) ((G b-G a)/γ (cut G a b t)) t := by
  have hd := h.inv_deriv (h.has_mass (coord_between G a b ht)).1
  refine (hd.comp t (coord_has G a b t)).congr_deriv ?_
  unfold cut
  rw [div_eq_mul_inv,mul_comm]

theorem Cdf.pathD (h : Cdf G γ) (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => D γ (cut G a b s) a) ((cut G a b t-a)*(G b-G a)) t := by
  refine ((h.diffD a (cut G a b t)).comp t (h.cut_has a b ht)).congr_deriv ?_
  have := h.pos (cut G a b t)
  field_simp

#print axioms Cdf.pathD
end AppendixE.End
