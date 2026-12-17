import VerifiedABCD

/-! The current numbered applications of the comparison and the finite
path calculation. All references to prices use the adjusted path cost. -/

noncomputable section
namespace MainPaper.Benchmark
open AppendixA AppendixB AppendixC.Source AppendixD AppendixABCD Grid MeasureTheory Set
set_option maxHeartbeats 1500000

/-- Lemma 6.1. -/
theorem separation {g : ℝ → ℝ} (hg : Estimator g) :
    (∀ m n, risk g m ≤ 46/135 → risk g n ≤ 46/135 → |m-n| ≤ 3.6 →
      StrictConvexOn ℝ (uIcc m n) (risk g)) ∧
    (∀ m, risk g m ≤ 0.34 → ∃ l r, l ≤ r ∧ r-l < 1.5 ∧
      component g m = Icc l r ∧ StrictConvexOn ℝ (Icc l r) (risk g)) ∧
    (∀ m n, risk g m ≤ 0.34 → risk g n ≤ 0.34 → component g m ≠ component g n →
      3.6 < |m-n|) :=
  ⟨fun _ _ => gaussian_separation hg,fun _ => component_interval hg,
    fun _ _ => component_gap hg⟩

def adjusted (F : ℤ → Prop) := scaled '' {c : ℤ | F c}

theorem adjusted_least {F : ℤ → Prop} {v : ℤ} (h : Least F v) :
    IsLeast (adjusted F) (scaled v) := by
  refine ⟨⟨v,h.1,rfl⟩,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (h.2 c hc)) (by norm_num)

/-- Proposition 6.2. The numbers are attained adjusted minima. -/
theorem exact_minima :
    IsLeast (adjusted (CompleteAt (make inputs))) 0.1665333834297198835 ∧
    IsLeast (adjusted (Fail (make inputs))) 0.1670340399629289185 := by
  constructor
  · convert adjusted_least certified_graph.all using 1
    norm_num [scaled]
  · convert adjusted_least certified_graph.failures using 1
    norm_num [scaled]

variable {g : ℝ → ℝ}

/-- All draws of every realization have admissible edges and complete
adjusted bills. Their average is bounded by the original restricted cost. -/
theorem rounded {n : ℕ} (hg : Estimator g) (Z : Family g (Fin (n+1)))
    (hz : StrictMono Z.z) (B : Book (Fin (n+1))) (hr : Z.Realizes B) :
    (∀ o, ∀ e ∈ B.edges, ok (B.vertex o e.1) (Grid.mirror (B.vertex o e.2))) ∧
    (∀ o, CompleteAt (make inputs) (B.billNet 0 (Fin.last n) o)) ∧
    B.average 0 (Fin.last n) ≤ restrictedValue g ∧
    0.1665333834297198835 +
      (1-B.passMass 0 (Fin.last n))*(0.1670340399629289185-0.1665333834297198835) ≤
      restrictedValue g := by
  have hchain : Chain (Fin (n+1)) Finset.univ B.edges 0 (Fin.last n) :=
    hr.1.symm ▸ OrderedList.chain n
  have h := B.conclusions _ _ hchain
  have hp : B.average 0 (Fin.last n) ≤ restrictedValue g :=
    h.transfer.trans (Z.integrated B hg hz hr weights_ok)
  exact ⟨B.allowed,h.admissible,hp,h.simultaneous.trans hp⟩

theorem two_minima (hg : Estimator g) :
    IsLeast (adjusted (CompleteAt (make inputs))) 0.1665333834297198835 ∧
    IsLeast (adjusted (Fail (make inputs))) 0.1670340399629289185 ∧
    (∃ (n : ℕ) (Z : Family g (Fin n)), n ≤ 14 ∧ StrictMono Z.z ∧ range Z.z = kept g) ∧
    (∀ _Z : Family g (Fin 0),
      let c := Grid.empty - Grid.delta
      CompleteAt (make inputs) c ∧ Fail (make inputs) c ∧ scaled c ≤ restrictedValue g) ∧
    ∀ (n : ℕ) (Z : Family g (Fin (n+1))), StrictMono Z.z →
      (∃ B, Z.Realizes B) ∧ ∀ B, Z.Realizes B →
        (∀ o, ∀ e ∈ B.edges, ok (B.vertex o e.1) (Grid.mirror (B.vertex o e.2))) ∧
        (∀ o, CompleteAt (make inputs) (B.billNet 0 (Fin.last n) o)) ∧
        B.average 0 (Fin.last n) ≤ restrictedValue g := by
  obtain ⟨n,Z,hb,hz⟩ := family_bounded hg
  refine ⟨exact_minima.1,exact_minima.2,⟨n,Z,hb,hz,Z.exact_range hg⟩,?_,?_⟩
  · intro Z₀
    exact ⟨certified_empty.1,certified_empty.2.1,
      certified_empty.2.2.trans (Z₀.empty_integral hg)⟩
  intro n Z hz
  refine ⟨Z.realize hg hz,fun B hr => ?_⟩
  obtain ⟨ha,hb,hc,_⟩ := rounded hg Z hz B hr
  exact ⟨ha,hb,hc⟩

variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]

/-- Theorem 6.3 for arbitrary controlled states and their fitted estimator. -/
theorem path_localization (hx : P.map Prod.fst = Bayes.source)
    (hb : jointJ P (jointReceiver P) < ENNReal.ofReal Jfail) :
    Location (jointReceiver P) ∧ ExteriorLow (jointReceiver P) :=
  ⟨(joint_branches hx hb).1,(joint_branches hx hb).2.1⟩

def Neighbors (g : ℝ → ℝ) (m : ℝ) : Prop :=
  |m| < 3.50 ∧ ∃ l r, Consecutive g l m ∧ Consecutive g m r ∧
    6.03 < m-l ∧ m-l < 7.35 ∧ 6.03 < r-m ∧ r-m < 7.35 ∧
    |l| < 10.85 ∧ |r| < 10.85 ∧
    risk g l ≤ 0.11 ∧ risk g m ≤ 0.11 ∧ risk g r ≤ 0.11

theorem nearest_neighbors (hg : Estimator g) (h : Location g)
    {m : ℝ} (hm : NearestZero g m) : Neighbors g m := by
  have ha := hm.small h hg
  have hw : |m| ≤ 7.50 := by linarith
  obtain ⟨r,hr,_⟩ := h.next hg hm.1 hw
  obtain ⟨y,hy,_⟩ := (h.mirror hg).next (reflect_estimator hg)
    (mirror_center hg hm.1) (by rw [abs_neg]; exact hw)
  have hl : Consecutive g (-y) m := by
    simpa only [neg_neg] using unmirror_pair hg hy
  obtain ⟨hma,hmb⟩ := abs_lt.mp ha
  obtain ⟨a,b,c,d⟩ := h.middle _ _ hl (by linarith [hl.ordered]) (by linarith)
  obtain ⟨e,f,_,j⟩ := h.middle _ _ hr (by linarith) (by linarith [hr.ordered])
  exact ⟨ha,-y,r,hl,hr,a,b,e,f,abs_lt.mpr ⟨by linarith,by linarith⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩,c,d,j⟩

/-- Corollary 6.4. Both choices are allowed in a tie for nearest center. -/
theorem middle_centers (hx : P.map Prod.fst = Bayes.source)
    (hb : jointJ P (jointReceiver P) < ENNReal.ofReal Jfail) :
    let g := jointReceiver P
    ((∃ l r, centralCenters g = {l,r} ∧ l < 0 ∧ 0 < r) ∨
      (∃ l c r, centralCenters g = {l,c,r} ∧ l < c ∧ c < r ∧ l < 0 ∧ 0 < r)) ∧
    (∃ m, NearestZero g m) ∧ ∀ m, NearestZero g m → Neighbors g m := by
  intro g
  let : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hg : Estimator g := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
  have h := (path_localization hx hb).1
  exact ⟨h.central_lists hg,h.select_nearest hg,fun _ hm => nearest_neighbors hg h hm⟩

#print axioms separation
#print axioms exact_minima
#print axioms rounded
#print axioms two_minima
#print axioms path_localization
#print axioms middle_centers
end MainPaper.Benchmark
