import MScalarRank
import MScalarSpace
import MOrderedGroups

/-! A layout records each group's mass, conditional state law, and mean action.
Contiguity of the underlying state intervals is unnecessary for this comparison. -/
noncomputable section
namespace MainPaper.Scalar
open MeasureTheory Finset MainPaper.Ordered
set_option maxHeartbeats 1600000

structure Layout (n : ℕ) where
  m : Fin n → ℝ
  pos : ∀ i, 0 < m i
  state : Fin n → Measure ℝ
  prob : ∀ i, IsProbabilityMeasure (state i)
  diffuse : ∀ i, NullSingletonClass (state i)
  sq : ∀ i, MemLp id 2 (state i)
  z : Fin n → ℝ

structure Shape (n : ℕ) where
  f : Fin n → ℝ → ℝ
  meas : ∀ i, Measurable (f i)
  sq : ∀ i, MemLp (f i) 2 ranks
  zero : ∀ i, (∫ u, f i u ∂ranks) = 0

variable {n : ℕ} (θ : Layout n) (V : Shape n)

def action (i : Fin n) (x : ℝ) := θ.z i + V.f i (rank (θ.state i) x)
def byRank (i : Fin n) (u : ℝ) := θ.z i + V.f i u
def ctrl (a : ℝ) := a * ∑ i, θ.m i * ∫ x, (action θ V i x - x)^2 ∂θ.state i

def group (i : Fin n) : Measure ℝ :=
  ENNReal.ofReal (θ.m i) • ranks.map (byRank θ V i)

def groups (i : ℕ) : Measure ℝ :=
  if hi : i < n then group θ V ⟨i,hi⟩ else 0

def proxy (a : ℝ) := ctrl θ V a + (∑ i ∈ range n, GaRisk (groups θ V i)) +
  ∑ i ∈ range (n-1), penalty (groups θ V i) (groups θ V (i+1))

def fitted (a : ℝ) := ctrl θ V a + GaRisk (∑ i ∈ range n, groups θ V i)

theorem byRank_meas (i : Fin n) : Measurable (byRank θ V i) :=
  measurable_const.add (V.meas i)

theorem byRank_sq (i : Fin n) : MemLp (byRank θ V i) 2 ranks :=
  (memLp_const (θ.z i)).add (V.sq i)

theorem group_mass (i : Fin n) : group θ V i Set.univ = ENNReal.ofReal (θ.m i) := by
  rw [group,Measure.smul_apply,Measure.map_apply (byRank_meas θ V i) MeasurableSet.univ,
    Set.preimage_univ]
  simp [ranks,Measure.restrict_apply,Real.volume_Ioo]

theorem groups_finite (i : ℕ) (hi : i < n) : IsFiniteMeasure (groups θ V i) := by
  constructor
  rw [groups,dite_eq_left hi,group_mass]
  exact ENNReal.ofReal_lt_top

theorem groups_pos (i : ℕ) (hi : i < n) : groups θ V i ≠ 0 := by
  rw [← Measure.measure_univ_pos,groups,dite_eq_left hi,group_mass]
  exact ENNReal.ofReal_pos.mpr (θ.pos _)

theorem groups_sq (i : ℕ) (hi : i < n) :
    Integrable (fun x => x^2) (groups θ V i) := by
  rw [groups,dite_eq_left hi,group]
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
    (byRank_meas θ V _).aemeasurable).mpr (byRank_sq θ V _).integrable_sq

theorem proxy_le (a : ℝ) (hn : 0 < n) (ho : OrderedSupports (groups θ V) n) :
    proxy θ V a ≤ fitted θ V a := by
  unfold proxy fitted
  rw [add_assoc]
  exact add_le_add_right (adjacent_lower (groups_finite θ V) (groups_pos θ V)
    (groups_sq θ V) hn ho) _

theorem group_first (i : Fin n) : (∫ x, x ∂group θ V i) = θ.m i * θ.z i := by
  rw [group, integral_smul_measure, ENNReal.toReal_ofReal (θ.pos i).le,smul_eq_mul,
    integral_map (f:=fun x : ℝ => x) (byRank_meas θ V i).aemeasurable measurable_id.aestronglyMeasurable]
  unfold byRank
  rw [integral_add (integrable_const _) ((V.sq i).integrable (by norm_num)),
    V.zero i, add_zero, integral_const]
  simp [Measure.real,ranks,Measure.restrict_apply,Real.volume_Ioo]

theorem rank_mp (i : Fin n) :
    MeasurePreserving (rank (θ.state i)) (θ.state i) ranks := by
  let := θ.prob i
  let := θ.diffuse i
  exact ⟨rank_meas _,rank_uniform _⟩

theorem action_sq (i : Fin n) : MemLp (action θ V i) 2 (θ.state i) :=
  (byRank_sq θ V i).comp_measurePreserving (rank_mp θ i)

theorem group_action (i : Fin n) :
    group θ V i = ENNReal.ofReal (θ.m i) • (θ.state i).map (action θ V i) := by
  have hmp := rank_mp θ i
  unfold group
  rw [← hmp.map_eq,Measure.map_map (byRank_meas θ V i) hmp.measurable]
  rfl

theorem ctrl_eq (a : ℝ) {S : ℝ → ℝ} (hs : ∀ i, S =ᵐ[θ.state i] action θ V i) :
    ctrl θ V a = a * ∫ x, (S x - x)^2 ∂(∑ i, ENNReal.ofReal (θ.m i) • θ.state i) := by
  have hi (i : Fin n) : Integrable (fun x => (S x - x)^2) (θ.state i) := by
    apply ((action_sq θ V i).sub (θ.sq i)).integrable_sq.congr
    filter_upwards [hs i] with x hx
    simp only [Pi.sub_apply,id_eq,hx]
  rw [ctrl, integral_finsetSum_measure (fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (θ.pos i).le,smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hs i] with x hx
  rw [hx]

end MainPaper.Scalar
