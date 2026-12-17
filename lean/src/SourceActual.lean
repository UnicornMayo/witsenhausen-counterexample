import SourceEnds
import SourceHats
import SourceNet
import Receipts

/-! Applications to the actual graph. The required table checks are listed
in Grid.Receipts. Their concrete evaluation is isolated in Certified.lean. -/
namespace AppendixC.Source.Split
open Grid MeasureTheory

theorem actual_total [Grid.Receipts] : totalMass inputs = total := mass_from_zero Grid.Receipts.source_total

theorem actual_gap [Grid.Receipts] (a b : V) (hk : 72 ≤ sep a b) :
    gap (make inputs) a b = openSource inputs a b +
      (if key a ≤ key b then binary (make inputs) a b else binary (make inputs) b a) :=
  gap_source Grid.Receipts.shape_check actual_total a b hk

theorem actual_end [Grid.Receipts] (a : V) :
    right (make inputs) a =
      ∑ u ∈ Finset.Ico 1 (3841-4*a.1.val),
        exteriorPrice inputs a.1.val a.2.val u * nodeMass inputs a.1.val u :=
  end_source Grid.Receipts.source_length a

theorem actual_floor [Grid.Receipts] (a b : V) (u : ℕ) :
    -20000000 ≤ nodeCap inputs a.1.val a.2.val 0 ∧
    -20000000 ≤ exteriorPrice inputs a.1.val a.2.val u ∧
    -20000000 ≤ gapPrice inputs a.1.val b.1.val a.2.val b.2.val (sep a b) u :=
  floor_bounds Grid.Receipts.shape_check a b u

lemma mass_nodes {t : Rows} (hl : (t[0]?.getD #[]).size ≤ 1601) :
    (∑ i : Node, mu t i.val) = totalMass t := by
  rw [← Finset.sum_subtype (Finset.Icc (-1600:ℤ) 1600) (fun _ => Iff.rfl) (mu t)]
  calc
    _ = ∑ i ∈ Finset.Icc (-1920:ℤ) 1920, mu t i := by
      apply Finset.sum_subset
      · intro i hi; simp only [Finset.mem_Icc] at *; omega
      · intro i hi hn
        simp only [Finset.mem_Icc] at hn
        exact pad_zero hl (by omega)
    _ = _ := by
      symm
      unfold totalMass
      apply Finset.sum_bij (fun (u:ℕ) _ => (u:ℤ) - 1920)
      · intro u hu; simp only [Finset.mem_Ico,Finset.mem_Icc] at *; omega
      · intro u hu v hv he; omega
      · intro i hi
        refine ⟨(i+1920).toNat,?_,?_⟩ <;> simp only [Finset.mem_Ico,Finset.mem_Icc] at * <;> omega
      · exact fun _ _ => rfl

theorem actual_nodes [Grid.Receipts] : (∑ i : Node, mu inputs i.val) = 1999871702 :=
  (mass_nodes Grid.Receipts.source_length).trans actual_total

/-- The remaining analytic interface for the source. Each site list
must supply active comparison witnesses and the signed charge bound.
The law on the 3201 interpolation nodes is constructed here. -/
theorem actual_expected [Grid.Receipts] {Ω : Type*} [Fintype Ω] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : Law Ω) (y : ℝ → ℝ) (node : Ω → Node → ℤ)
    (extra : Ω → ℤ) (credit : ℝ)
    (hν : ν.real Set.univ ≤ 1) (hhat : ∀ i, Integrable (tent i) ν)
    (hy : Integrable y ν)
    (hpoint : ∀ᵐ x ∂ν, x ∈ Set.Icc (-20:ℝ) 20 ∧ ∃ draw : Ω → ℝ,
      Support p (1/20) (y x) draw ∧
      ∀ q : Law Node, q.w = (fun i => tent i x) →
        Cell q (1/80) (fun i => (i.val:ℝ)/80-x) →
        ∀ o, Support q (1/80) (draw o) (fun i => (node o i : ℝ) / S))
    (hmass : ∀ i : Node, (mu inputs i.val : ℝ) / S ≤ ∫ x, tent i x ∂ν)
    (hfloor : ∀ o i, -20000000 ≤ node o i)
    (hcharge : p.avg (fun o => (extra o : ℝ)/(S : ℝ)^2) ≤ credit) :
    p.avg (fun o => net ((∑ i : Node, mu inputs i.val * node o i) + extra o)) ≤
      (∫ x, y x ∂ν) + credit := by
  apply expected_net ν p tent y node (fun i => mu inputs i.val)
    extra credit hν hhat hy _ hmass actual_nodes hfloor hcharge
  filter_upwards [hpoint] with x hx
  obtain ⟨hx,draw,hdraw,hmesh⟩ := hx
  obtain ⟨q,hw,hc⟩ := hat_law hx
  exact ⟨draw,q,hdraw,hw,hmesh q hw hc⟩

#print axioms actual_gap
#print axioms actual_end
#print axioms actual_expected

end AppendixC.Source.Split
