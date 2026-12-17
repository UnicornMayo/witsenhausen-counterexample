import CRound

open AppendixC.Source Finset MeasureTheory
noncomputable section
namespace GridTransfer
variable {Ω I E N : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype N]
variable {η ν a : ℝ} {B : Book Ω I E η ν}

namespace Path
variable (P : Path B a)

/-- The nonzero linear basis weights live on the two ends of a cell.
At a vertex use that vertex twice. The last condition says no rounded
site lies between the state and either positive-weight endpoint. -/
structure Mesh (nodes : N → ℝ) (x h : ℝ) (hat : N → ℝ) where
  law : Law Bool
  idx : Bool → N
  weights : ∀ f : N → ℝ, (∑ i, hat i*f i) = law.avg (fun b => f (idx b))
  draw : Draw law h x (fun b => nodes (idx b))
  sides : ∀ o i b, (P.Z o i ≤ x → P.Z o i ≤ nodes (idx b)) ∧
    (x ≤ P.Z o i → nodes (idx b) ≤ P.Z o i)

variable {nodes : N → ℝ} {x h : ℝ} {hat : N → ℝ}

theorem mesh_tests (ha : 0 ≤ a) (m : P.Mesh nodes x h hat) (u : Ω × (I → Bool))
    (f : N → ℝ) (hn : ∀ i, P.Tests u (nodes i) (f i) (Incident (P.Z u.1) (nodes i))) :
    P.Tests u x ((∑ i, hat i*f i) - a*h^2/4) (Inside (P.Z u.1) x) := by
  rw [m.weights]
  have hc (c : ℝ) (hb : ∀ i, f i ≤ c) : m.law.avg (fun b => f (m.idx b)) - a*h^2/4 ≤ c := by
    have hw := m.law.mono (f := fun b => f (m.idx b)) (g := fun _ => c) fun _ => hb _
    rw [avg_const] at hw
    exact (sub_le_self _ (by positivity)).trans hw
  have hs (y : ℝ) (hb : ∀ b, f (m.idx b) ≤ P.c+a*(y-nodes (m.idx b))^2) :
      m.law.avg (fun b => f (m.idx b)) - a*h^2/4 ≤ P.c+a*(y-x)^2 := by
    simp only [show ∀ z : ℝ, (y-z)^2 = (z-y)^2 from fun z => by ring] at hb ⊢
    exact sub_le_iff_le_add.mpr ((m.law.mono hb).trans (sq_avg m.draw ha y P.c))
  refine ⟨hc _ fun i => (hn i).cap, fun he => hc _ fun i => (hn i).empty he, ?_, ?_, ?_⟩
  · intro i hi
    apply sub_le_iff_le_add.mpr
    refine le_trans (b := m.law.avg (fun b => P.onSite u i (nodes (m.idx b)))) ?_
      (semiconcave_avg (f := P.onSite u i) ha m.draw (fun _ => Set.mem_univ _) (P.state _ _ _))
    exact m.law.mono fun b => (hn _).site i
      ⟨fun j hj => (m.sides u.1 j b).1 (hi.1 j hj).le,
       fun j hj => (m.sides u.1 j b).2 (hi.2 j hj).le⟩
  · intro i y sign side last bound feas
    refine hs y fun b => (hn _).ray i y sign side last ?_ feas
    rcases side with rfl | rfl
    · linarith only [(m.sides u.1 i b).1 (by linarith only [bound])]
    · linarith only [(m.sides u.1 i b).2 (by linarith only [bound])]
  · intro e y hl hr ho hy hz
    exact hs y fun b => (hn _).gap e y ((m.sides _ _ b).1 hl) ((m.sides _ _ b).2 hr) ho hy hz

theorem pointwise (ha : 0 ≤ a) (hη : 0 < η) (m : P.Mesh nodes x h hat)
    (f : Ω × (I → Bool) → N → ℝ)
    (hn : ∀ u i, P.Tests u (nodes i) (f u i) (Incident (P.Z u.1) (nodes i)))
    {H : ℝ} (hH : P.Active x H) :
    (∑ i, hat i * B.law.avg (fun u => f u i)) ≤ H + a*(η^2+h^2)/4 := by
  rw [← swap]
  have hh := P.round_min hη ha hH _ fun u => P.mesh_tests ha m u (f u) (hn u)
  rw [avg_shift] at hh
  linarith only [hh]

end Path

def margin (a η h q total : ℝ) := q*(1-total)+a*(η^2+h^2)/4

lemma mass_loss {q : ℝ} {mass exact price : N → ℝ} (hq : 0 ≤ q)
    (h : ∀ i, mass i ≤ exact i) (h1 : ∑ i, exact i ≤ 1) (hl : ∀ i, -q ≤ price i) :
    (∑ i, mass i * price i) ≤ (∑ i, exact i * price i) + q*(1-∑ i, mass i) := by
  calc
    _ ≤ ∑ i, (exact i * price i + q * (exact i - mass i)) := by
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (hl i))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h1 _) hq) _

variable [Fintype E] (P : Path B a)
def adjusted (B : Book Ω I E η ν) (a h q : ℝ) (mass : N → ℝ)
    (f : Ω × (I → Bool) → N → ℝ) (u : Ω × (I → Bool)) :=
  (∑ i, mass i * f u i) + B.cost u - margin a η h q (∑ i, mass i)

/-- Proposition C.1. G is the source restricted to I. The last inequality
is the continuous Bellman comparison (eq:bridge) with expected weights.
All errors are charged once, even for the empty path. -/
theorem grid_transfer (G : Measure ℝ) [IsFiniteMeasure G]
    (hG : G.real Set.univ ≤ 1) {h q : ℝ} (ha : 0 ≤ a) (hη : 0 < η)
    (hν : 0 ≤ ν) (hq : 0 ≤ q)
    (nodes mass : N → ℝ) (hat : N → ℝ → ℝ) (f : Ω × (I → Bool) → N → ℝ)
    (Y H : ℝ → ℝ) (hy : Integrable Y G)
    (hhat : ∀ i, Integrable (hat i) G)
    (hmass : ∀ i, 0 ≤ mass i ∧ mass i ≤ ∫ x, hat i x ∂G)
    (hfloor : ∀ u i, -q ≤ f u i)
    (hn : ∀ u i, P.Tests u (nodes i) (f u i) (Incident (P.Z u.1) (nodes i)))
    (hx : ∀ᵐ x ∂G, P.Active x (Y x) ∧ Nonempty (P.Mesh nodes x h (fun i => hat i x)))
    (bridge : (∫ x, Y x ∂G) + B.exactCost ≤ ∫ x, H x ∂G) :
    B.law.avg (adjusted B a h q mass f) ≤ ∫ x, H x ∂G := by
  let price := fun i => B.law.avg (fun u => f u i)
  let err := a*(η^2+h^2)/4
  have hh : (∑ i, ∫ x, hat i x ∂G) ≤ 1 := by
    rw [← integral_finsetSum univ (fun i _ => hhat i)]
    have he : (fun x => ∑ i, hat i x) =ᵐ[G] (fun _ => (1:ℝ)) := by
      filter_upwards [hx] with x hxx
      obtain ⟨m⟩ := hxx.2
      simpa only [mul_one,avg_const] using (m.weights (fun _ => 1))
    rw [integral_congr_ae he,integral_const,smul_eq_mul,mul_one]
    exact hG
  have hi : ∀ i ∈ univ, Integrable (fun x => hat i x * price i) G :=
    fun i _ => (hhat i).mul_const _
  have he : (fun x => ∑ i, hat i x * price i) ≤ᵐ[G] fun x => Y x + err := by
    filter_upwards [hx] with x hxx
    exact P.pointwise ha hη hxx.2.some f hn hxx.1
  have hm := integral_mono_ae (integrable_finsetSum univ hi) (hy.add (integrable_const _)) he
  simp only [Pi.add_apply] at hm
  rw [integral_finsetSum univ hi, integral_add hy (integrable_const _), integral_const, smul_eq_mul] at hm
  simp only [integral_mul_const] at hm
  have hl := mass_loss hq (fun i => (hmass i).2) hh
    (price := price) (fun i => law_floor B.law fun u => hfloor u i)
  have he' : G.real Set.univ * err ≤ err :=
    mul_le_of_le_one_left (by unfold err; positivity) hG
  have heq : B.law.avg (adjusted B a h q mass f) =
      (∑ i, mass i * price i) + B.law.avg B.cost - margin a η h q (∑ i, mass i) := by
    unfold adjusted
    rw [avg_shift]
    unfold price
    rw [← swap]
    simp only [Law.avg,mul_add,sum_add_distrib]
  rw [heq]
  change _ + _ - (q*(1-∑ i, mass i)+err) ≤ _
  unfold err at he' ⊢
  linarith only [hm,hl,he',B.compare hη hν,bridge]
end GridTransfer
