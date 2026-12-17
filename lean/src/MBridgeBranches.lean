import MBridgeBranchesCount

/-! Theorems 6.5 and 6.6. Theorem 6.5 is single_switch in the imported
MBridgeBranchesSingle. Theorem 6.6 takes an arbitrary joint law of the
initial state and action and covers every best response. Its final
assertion uses a comparison policy only for the strict cost bound. -/
noncomputable section
namespace MainPaper.Branches
open MeasureTheory Set Function Filter Topology AppendixA AppendixB AppendixD AppendixABCD
set_option maxHeartbeats 1800000

variable {S T g : ℝ → ℝ} {m : ℝ}

/-- The exterior risk centers l,r are the first ones outside the central
interval. C and D are the actual sets of centers and discontinuities in
the closed interval [l,r]. Chain supplies a full analytic branch for each
center. The piece through m has both of the larger jumps as endpoints. -/
def CentralProfile (S g : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ (l r p q : ℝ) (C D : Finset ℝ), Center g l ∧ Center g r ∧ l < -7.50 ∧ 7.50 < r ∧
    (∀ x, Center g x → x ∈ Ioo l r → |x| ≤ 7.50) ∧
    (C.card = 4 ∨ C.card = 5) ∧ Chain S g l r C.card ∧
    (∀ x, x ∈ C ↔ x ∈ Icc l r ∧ Center g x) ∧
    (∀ x ∈ C, S x = x ∧ ContinuousAt S x ∧ ∃! v, Minimum g x v) ∧
    D.card + 1 = C.card ∧ (∀ x, x ∈ D ↔ x ∈ Icc l r ∧ ¬ ContinuousAt S x) ∧
    (∀ x ∈ D, Switch S g x 5.03) ∧
    Piece S g m p q ∧ p < m ∧ m < q ∧ p ∈ D ∧ q ∈ D ∧
    Switch S g p 5.43 ∧ Switch S g q 5.43

theorem assemble (hg : Estimator g) (hs : ∀ x, Minimum g x (S x))
    (h : CentralBranches S g m) : CentralProfile S g m := by
  obtain ⟨l,r,a,p,q,b,i,j,cl,cr,hl,hr,hi,hL,hR,hcount,hp,hq,h₁,h₂⟩ := h
  obtain ⟨t,w⟩ := chain hL hR
  obtain ⟨C,hC,hx,hc⟩ := t.centers hg hs
  obtain ⟨D,hD,hy,hd⟩ := t.jumps hg hs
  have hlc := (hc l ((hx l).mpr ⟨left_mem_Icc.mpr t.span.le,cl⟩)).2.1
  have hrc := (hc r ((hx r).mpr ⟨right_mem_Icc.mpr t.span.le,cr⟩)).2.1
  have hp' := hL.inside.1.trans_le hL.inside.2.1
  have hq' := hR.inside.2.1.trans_lt hR.inside.2.2
  have sp := large_switch h₁
  have sq := large_switch h₂
  refine ⟨l,r,p,q,C,D,cl,cr,hl,hr,hi,by rwa [hC],by rwa [hC],hx,hc,
    hD.trans hC.symm,?_,hd,w,hp,hq,
    (hy p).mpr ⟨⟨hp',hp.trans (hq.trans hq')⟩,sp.discontinuous (by norm_num) hg hs⟩,
    (hy q).mpr ⟨⟨(hp'.trans hp).trans hq,hq'⟩,sq.discontinuous (by norm_num) hg hs⟩,sp,sq⟩
  intro x
  rw [hy]
  constructor
  · exact fun hh => ⟨⟨hh.1.1.le,hh.1.2.le⟩,hh.2⟩
  rintro ⟨⟨hx₁,hx₂⟩,hn⟩
  exact ⟨⟨hx₁.lt_of_ne (by rintro rfl; exact hn hlc),
    hx₂.lt_of_ne (by rintro rfl; exact hn hrc)⟩,hn⟩

/-- Theorem 6.6 for the fitted estimator of any low-cost joint law.
The pointwise best response need not be the original sender. -/
theorem central_branches {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hx : P.map Prod.fst = Bayes.source)
    (hb : jointJ P (jointReceiver P) < ENNReal.ofReal Jfail) :
    (∃ m, NearestZero (jointReceiver P) m) ∧
    (∃ S : ℝ → ℝ, ∀ x, Minimum (jointReceiver P) x (S x)) ∧
    ∀ S : ℝ → ℝ, (∀ x, Minimum (jointReceiver P) x (S x)) → StrictMono S ∧
      ∀ m, NearestZero (jointReceiver P) m → CentralProfile S (jointReceiver P) m := by
  obtain ⟨_,_,hm,hS,h⟩ := AppendixABCD.joint_branches hx hb
  let : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hg : Estimator (jointReceiver P) := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
  exact ⟨hm,hS,fun S hs => ⟨strict_best hg hs,fun m hc => assemble hg hs (h S hs m hc)⟩⟩

def HasVersion (S : ℝ → ℝ) : Prop :=
  (∃ m, NearestZero (receiver S) m) ∧
  ∃ V : ℝ → ℝ, Monotone V ∧ V =ᵐ[Bayes.source] S ∧ receiver V = receiver S ∧
    (∀ x, Minimum (receiver S) x (V x)) ∧
    ∀ m, NearestZero (receiver S) m → CentralProfile V (receiver S) m

/-- The last assertion of Theorem 6.6 needs only a feasible comparison
strictly below Jfail. The fitted estimator stays the same everywhere. -/
theorem optimal_version (hs : Measurable S) (ho : Minimizes S (receiver S))
    (ht : Measurable T) (hg : Measurable g)
    (hb : J T g < ENNReal.ofReal Jfail) : HasVersion S := by
  obtain ⟨hm,V,hv⟩ := AppendixABCD.original hs ho ((ho T g ht hg).trans_lt hb)
  have hv' := hv.1.2.2.2.2.2.best
  exact ⟨hm,V,hv.1.1.monotone,hv.1.2.1,hv.1.2.2.1,hv',fun m hc =>
    assemble (Bayes.fitted_source hs).regular hv' (hv.2 m hc).1⟩

theorem optimal_version_of_feasible (hs : Measurable S) (ho : Minimizes S (receiver S))
    (ht : Measurable T) (hg : Measurable g)
    (hb : J T g ≤ ENNReal.ofReal 0.16692231009566) : HasVersion S :=
  optimal_version hs ho ht hg (hb.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by unfold Jfail; norm_num : 0 < Jfail)).mpr
      (by unfold Jfail; norm_num)))

#print axioms single_switch
#print axioms assemble
#print axioms central_branches
#print axioms optimal_version
#print axioms optimal_version_of_feasible
end MainPaper.Branches
