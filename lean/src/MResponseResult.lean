import MResponseVariation
import MResponseVector
import MResponsePolicy
import MResponseGram

noncomputable section
namespace MainPaper.Response
open Set MeasureTheory MainPaper.Carry MainPaper.Strict Function Filter Topology AppendixF Matrix
open MainPaper.Scalar (rank)
set_option maxHeartbeats 2600000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Measure ℝ} [IsProbabilityMeasure G]
variable {a : ℝ} {S γ Q T : ℝ → ℝ}

def Contraction (b : Regular Q T a) (u : ι → ℝ) : Prop :=
  (Γ b u).PosDef ∧ (Λ b u - Γ b u).PosDef ∧
  (∀ z ∈ spectrum ℂ ((response b u).map Complex.ofReal), z.im = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
  ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    (∀ z, z ⬝ᵥ (Γ b u *ᵥ z) ≤ ρ * (z ⬝ᵥ (Λ b u *ᵥ z))) ∧
    (∀ z, weightedNorm b u (response b u *ᵥ z) ≤ ρ * weightedNorm b u z) ∧
    (∀ z w, weightedNorm b u (response b u *ᵥ z - response b u *ᵥ w) ≤
      ρ * weightedNorm b u (z-w))

def Crossings (G : Measure ℝ) (a : ℝ) (e : ℝ → ℝ → ℝ)
    (mid u direction : ι → ℝ) : Prop :=
  ∃ v : ℝ → ι → ℝ, v 0 = u ∧ HasDerivAt v direction 0 ∧
    ∀ᶠ ε in 𝓝 (0 : ℝ), (∃ V : ℝ → ℝ, ∀ x, Minimum a (e ε) x (V x)) ∧
      (∀ i, v ε i ∈ U) ∧
      (∀ V : ℝ → ℝ, (∀ x, Minimum a (e ε) x (V x)) → ∀ i y,
        (leftLim V y < mid i ∧ mid i < rightLim V y) ↔ rank G y = v ε i)

/-- Corollary 3.4 for a finite family of distinct switches. The estimator
in the crossing statement is fitted to the assigned sender policy. -/
theorem switch_response (hc : Continuous γ) (hp : ∀ x, 0 < γ x)
    (he : G = volume.withDensity (fun x => ENNReal.ofReal (γ x)))
    (P : Policy G a S) (ho : Optimal a G S) (x : ι → ℝ) (hi : Injective x)
    (hj : ∀ i, leftLim S (x i) < rightLim S (x i))
    (hm : ∀ i s, Minimum a (fitted (G.map S)) (x i) s ↔
      s = leftLim S (x i) ∨ s = rightLim S (x i)) :
    let q := quantile_density G hc hp he
    let b := regular q hc hp he P ho
    let u := rank G ∘ x
    let mid := fun i => (leftLim S (x i) + rightLim S (x i))/2
    (∀ i, d b u i = a * (rightLim S (x i) - leftLim S (x i)) / γ (x i)) ∧
    Contraction b u ∧
    ∀ z : ι → ℝ,
      let V := assignment q (S ∘ q.Q) u z
      (∀ ε, Measurable (V ε) ∧ MemLp (V ε) 2 G) ∧
      Crossings G a (fun ε => fitted (G.map (V ε))) mid u (response b u *ᵥ z) := by
  intro q b u mid
  have hin : Injective u := q.rank_strict.injective.comp hi
  have hu (i : ι) : u i ∈ U := q.mem _
  have hx (i : ι) : q.Q (u i) = x i := q.left _
  have hl (i : ι) : leftLim (S ∘ q.Q) (u i) = leftLim S (x i) := by
    rw [q.left_lim P.mono (hu i),hx]
  have hr (i : ι) : (S ∘ q.Q) (u i) = rightLim S (x i) := by
    rw [Function.comp_apply,hx,(P.right _).rightLim_eq]
  have hj' (i : ι) : leftLim (S ∘ q.Q) (u i) < (S ∘ q.Q) (u i) := by
    rw [hl,hr]
    exact hj i
  obtain ⟨A,hn,hA⟩ := b.extension
  refine ⟨?_,matrix_result b hA hn (policy_strict P q) u hin hu hj',?_⟩
  · intro i
    rw [d,(quantile_deriv q hc hp he (hu i)).deriv,hx,hl,hr,div_eq_mul_inv]
    ring
  intro z V
  refine ⟨fun ε => ⟨assignment_meas q b u z ε,assignment_mem q b u z ε⟩,?_⟩
  let e := fun ε => fitted (law (S ∘ q.Q) u z ε)
  have h0 : e 0 = fitted (G.map S) := by
    unfold e
    rw [law_base,q.rank_law P.mono.measurable]
  have hm' (i : ι) (s : ℝ) : Minimum a (e 0) (q.Q (u i)) s ↔
      s = leftLim (S ∘ q.Q) (u i) ∨ s = (S ∘ q.Q) (u i) := by
    rw [h0,hx,hl,hr]
    exact hm i s
  have hc' : ∀ ε, Continuous (e ε) := fun ε => fitted_cont (nonzero b.signal u z ε)
  have hs := switch_vector q hc hp he b u z hu hj' e
    (fun _ _ => AppendixA.risk_nonneg _ _) hc' (variation b hin hu z).1 hm'
  have he' : (fun ε => fitted (G.map (V ε))) = e :=
    funext fun ε => congrArg fitted (assignment_law q b u z ε)
  have hm'' : mid = fun i => (leftLim (S ∘ q.Q) (u i) + (S ∘ q.Q) (u i))/2 := by
    funext i
    rw [hl,hr]
  rw [he',hm'']
  exact hs

#print axioms switch_response
end MainPaper.Response
