import CBellmanSpacing

noncomputable section
open AppendixC.Source MeasureTheory
namespace GridTransfer
variable {Ω I E N : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype N]
  [Fintype E] {η ν a h q : ℝ} {B : Book Ω I E η ν} (P : Path B a)

/-- A floor on the exact nodal prices suffices even if the lower bounds
passed to the graph are much smaller. -/
theorem rounding_margin_exact (G : Measure ℝ) [IsFiniteMeasure G] (hG : G.real Set.univ ≤ 1)
    (ha : 0 ≤ a) (hη : 0 < η) (hν : 0 ≤ ν) (hq : 0 ≤ q)
    (nodes mass : N → ℝ) (hat : N → ℝ → ℝ)
    (f exactNode : Ω × (I → Bool) → N → ℝ)
    (Y H : ℝ → ℝ) (hy : Integrable Y G)
    (hhat : ∀ i, Integrable (hat i) G)
    (hmass : ∀ i, 0 ≤ mass i ∧ mass i ≤ ∫ x, hat i x ∂G)
    (hlower : ∀ o i, f o i ≤ exactNode o i)
    (hfloor : ∀ o i, -q ≤ exactNode o i)
    (hn : ∀ o i, P.Tests o (nodes i) (exactNode o i) (Incident (P.Z o.1) (nodes i)))
    (hx : ∀ᵐ x ∂G, P.Active x (Y x) ∧ Nonempty (P.Mesh nodes x h (fun i => hat i x)))
    (bridge : (∫ x, Y x ∂G) + B.exactCost ≤ ∫ x, H x ∂G) :
    B.law.avg (rawCost B mass f) - (q*(1-∑ i, mass i)+a*(η^2+h^2)/4) ≤ ∫ x, H x ∂G := by
  refine le_trans (sub_le_sub_right (B.law.mono ?_) _) (rounding_margin P G hG ha hη hν hq
    nodes mass hat exactNode Y H hy hhat hmass hfloor hn hx bridge)
  intro o
  exact add_le_add_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hlower o i) (hmass i).1) _

/-- The equality used in the spacing test, including degenerate draws.
The selected integer is the least spacing in the finite draw space. -/
theorem exact_interpolation {p : Law Ω} {d : ℝ} {idx : Ω → ℤ} (F : ℤ → ℝ)
    (hη : 0 < η) (h : Draw p η d (fun i => η * (idx i:ℝ))) :
    ∃ k : ℤ, (k:ℝ) ≤ d/η ∧ d/η ≤ (k:ℝ)+1 ∧
    (∀ i, idx i = k ∨ idx i = k+1) ∧
    (1-(d/η-k))*F k+(d/η-k)*F (k+1) = p.avg (fun i => F (idx i)) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ idx (exists_point p)
  have hu (i : Ω) : (idx i:ℝ) ≤ (idx j:ℝ)+1 := by
    apply le_of_mul_le_mul_left _ hη
    linarith only [h.diam i j]
  have hl := law_floor p (f := fun i => (idx i:ℝ)) (c := (idx j:ℝ))
    (fun i => by exact_mod_cast hj i (Finset.mem_univ _))
  have hb := p.mono (g := fun _ => (idx j:ℝ)+1) hu
  rw [avg_const] at hb
  have hm := h.mean
  rw [avg_scale] at hm
  have he : d/η = p.avg (fun i => (idx i:ℝ)) :=
    (div_eq_iff hη.ne').mpr (by rw [← hm,mul_comm])
  have hd (i : Ω) : idx i = idx j ∨ idx i = idx j + 1 := by
    have hm' : idx i ≤ idx j + 1 := by exact_mod_cast hu i
    have := hj i (Finset.mem_univ _)
    omega
  refine ⟨idx j,he.symm ▸ hl,he.symm ▸ hb,hd,le_antisymm
    (interpolate_gap F _ hη h.mean hd (fun _ => le_rfl)) ?_⟩
  have hn := interpolate_gap (fun k => -F k) (fun i => -F (idx i)) hη h.mean hd (fun _ => le_rfl)
  simp only [Law.avg,mul_neg,Finset.sum_neg_distrib] at hn ⊢
  linarith only [hn]
end GridTransfer
