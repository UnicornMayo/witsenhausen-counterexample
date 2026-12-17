import FEvDerivative
import ESeriesHeatApply

/-! Appendix F.2. The shift and variance expansion is absolutely summable
throughout the open strip |b| < 1. The recurrence test always succeeds
eventually, independently of the size of the shift. -/
noncomputable section
namespace AppendixF.Even
open Real MeasureTheory Set Filter Topology AppendixA AppendixE AppendixE.Series
open AppendixE.Series.Thermal
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

theorem contraction (a : ℝ) {b : ℝ} (hb : |b| < 1) (k : ℕ) :
    ∃ n, Small a b |a| |b| n k := by
  let ε := (1-|b|)/2
  have he : 0 < ε := by unfold ε;linarith only [hb]
  obtain ⟨n,hn⟩ := exists_nat_gt (max (k:ℝ) (max (2*|a|^2/ε^2) (|b| *k/ε)))
  obtain ⟨hk,ha,hb'⟩ := (show (k:ℝ) < n ∧ 2*|a|^2/ε^2 < n ∧ |b| *k/ε < n by
    simpa only [max_lt_iff] using hn)
  have hn' : k < n := by exact_mod_cast hk
  have hu : U |a| n k < ε := by
    rw [Thermal.U,div_lt_iff₀ (by positivity),←sq_lt_sq₀ (by positivity) (by positivity),
      mul_pow,sq_sqrt (by positivity),mul_pow]
    calc
      _ ≤ |a|^2 * (2*((n:ℝ)+1)) := by gcongr;linarith only [hk]
      _ = 2*|a|^2 * ((n:ℝ)+1) := by ring
      _ < ((n:ℝ)+1)*ε^2 * ((n:ℝ)+1) := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        exact (div_lt_iff₀ (sq_pos_of_pos he)).mp (lt_trans ha (lt_add_one _))
      _ = _ := by ring
  have hw : W |b| n k < |b|+ε := by
    rw [Thermal.W,div_lt_iff₀ (by positivity)]
    calc
      _ ≤ |b| * ((n:ℝ)+1+k) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact max_le (by linarith [(Nat.cast_nonneg (α:=ℝ) k)]) (by linarith)
      _ < _ := by linarith only [he,(div_lt_iff₀ he).mp hb']
  refine ⟨n,le_rfl,le_rfl,?_,by omega⟩
  have hx : ε + (|b|+ε) = 1 := by unfold ε;ring
  exact lt_of_lt_of_eq (add_lt_add hu hw) hx

theorem weighted_sum (a : ℝ) {b : ℝ} (hb : |b| < 1) (k : ℕ) :
    Summable (cost a b k) := by
  obtain ⟨_,h⟩ := contraction a hb k
  exact h.sum.1

def m (D ℓ : ℝ) (i : ℕ) := D^(i+1)*Gk D ℓ i

theorem center_m {D : ℝ} (hD : 0 < D) (ℓ : ℝ) (i : ℕ) :
    center D ℓ i = m D ℓ i := by rw [m,Gk_eq hD,center_eq hD]

theorem center_l1 (D ℓ : ℝ) (i : ℕ) :
    (∫ t : ℝ, ‖Space.K t * ψ i ((t+ℓ)/D)‖) ≤ √(π/2)*μ i := by
  rw [←constant,mul_assoc,←Space.K_first,←integral_mul_const]
  apply integral_mono (center_int _ _ _).norm (Space.K1_int.mul_const _)
  intro t
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Space.K_pos _)]
  exact mul_le_mul_of_nonneg_left (psi_bound _ _) (Space.K_pos _).le

theorem m_bound {D : ℝ} (hD : 0 < D) (ℓ : ℝ) (i : ℕ) :
    |m D ℓ i| ≤ √(π/2)*μ i := by
  rw [←center_m hD,Series.center,←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (center_l1 _ _ _)

theorem coefficient_exp (a b : ℝ) (z : ℂ) :
    HasSum (fun j => (P a b j : ℂ)*z^j) (Complex.exp (a*z+b*z^2/2)) :=
  generating a b z

theorem shift {D d : ℝ} (hD : 0 < D) (hd : 0 < d) (ℓ L : ℝ)
    (hb : |d^2/D^2-1| < 1) (k : ℕ) :
    HasSum (fun j => P ((ℓ-L)/D) (d^2/D^2-1) j * m D ℓ (k+j))
      (D^(k+1)*Gk d L k) := by
  let a := (ℓ-L)/D
  let b := d^2/D^2-1
  let r := d/D
  let F (i : ℕ) (t : ℝ) := P a b i * (Space.K t * ψ (i+k) ((t+ℓ)/D))
  have hf (i : ℕ) : Integrable (F i) volume := (center_int _ _ _).const_mul _
  have hs : Summable (fun i => ∫ t, ‖F i t‖) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun t => norm_nonneg _) _
      ((weighted_sum a hb k).mul_left (√(π/2)))
    intro i
    simp only [F,norm_mul,integral_const_mul,Real.norm_eq_abs]
    have ht := center_l1 D ℓ (i+k)
    simp only [Real.norm_eq_abs,abs_mul] at ht
    apply le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    unfold cost
    exact le_of_eq (by unfold b;ring)
  have ht := hasSum_integral_of_summable_integral_norm hf hs
  obtain ⟨_,h⟩ := contraction a hb k
  have he (t : ℝ) : (∑' i, F i t) = Space.K t * ψ k ((t+L)/d) / r^(k+1) := by
    have hw := (h.component (div_pos hd hD) (by rw [div_pow]) ((t+ℓ)/D)).mul_left (Space.K t)
    rw [show ((t+ℓ)/D-a)/(d/D)=(t+L)/d by unfold a;field_simp;ring,
      ←mul_div_assoc] at hw
    exact (hw.congr_fun (fun i => by unfold F b;ring)).tsum_eq
  simp_rw [he] at ht
  rw [integral_div] at ht
  have hh : center d L k / r^(k+1) = D^(k+1)*Gk d L k := by
    rw [Gk_eq hd,center_eq hd]
    unfold r
    rw [div_pow]
    field_simp
  rw [←hh]
  apply ht.congr_fun
  intro j
  unfold F
  rw [integral_const_mul,←center_m hD,add_comm k]
  rfl

#print axioms shift
#print axioms m_bound
end AppendixF.Even
