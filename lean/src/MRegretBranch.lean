import MRegretBranchList

/-! The central jump list for a best response to the fitted receiver of
any joint law below the comparison cost. This applies in particular if
the original sender randomizes and is far from a best response. -/
noncomputable section
namespace MainPaper.Cross
open AppendixA AppendixB AppendixD AppendixABCD MeasureTheory Set Filter Topology
open scoped ENNReal
set_option maxHeartbeats 2200000

def Flanking (J : Fin n → Jump) (m : ℝ) :=
  ∃ i k, (J i).x < m ∧ m < (J k).x ∧
    (∀ p, (J p).x < m → (J p).x ≤ (J i).x) ∧
    (∀ p, m < (J p).x → (J k).x ≤ (J p).x) ∧
    5.67 < (J i).size ∧ 5.67 < (J k).size

structure CentralJumps (S g : ℝ → ℝ) {n : ℕ} (J : Fin n → Jump) : Prop where
  count : n = 3 ∨ n = 4
  valid : ∀ i, (J i).Valid (1/25) (risk g)
  sep : ∀ i k, i < k → 5 < (J k).x-(J i).x
  inj : Function.Injective (fun i => (J i).x)
  size : ∀ i, 5.34 < (J i).size
  flank : ∃ m, NearestZero g m ∧ Flanking J m
  limits : ∀ i, Tendsto S (𝓝[<] (J i).x) (𝓝 (J i).l) ∧
    Tendsto S (𝓝[>] (J i).x) (𝓝 (J i).r) ∧
    ∀ u, Minimum g (J i).x u ↔ u = (J i).l ∨ u = (J i).r
  covers : ∃ l r, Center g l ∧ Center g r ∧ l < -7.50 ∧ 7.50 < r ∧
    (∀ x, Center g x → x ∈ Ioo l r → |x| ≤ 7.50) ∧ JumpCover S g l r J

variable {S g : ℝ → ℝ} {m : ℝ} {n : ℕ} {J : Fin n → Jump}

theorem CentralJumps.exact_ties (h : CentralJumps S g J) :
    ∃ l r, Center g l ∧ Center g r ∧ l < -7.50 ∧ 7.50 < r ∧
      (∀ x, Center g x → x ∈ Ioo l r → |x| ≤ 7.50) ∧
      ∀ z, (∃ i, (J i).x = z) ↔ z ∈ Ioo l r ∧ ¬ ∃! s, Minimum g z s := by
  obtain ⟨l,r,hl,hr,h₁,h₂,h₃,h₄⟩ := h.covers
  exact ⟨l,r,hl,hr,h₁,h₂,h₃,h₄.exact_ties⟩

theorem central_jumps_from_branches (hs : SharpGap g) (hm : NearestZero g m)
    (hm' : |m| < 3.50) (hb : CentralBranches S g m) :
    ∃ n : ℕ, ∃ J : Fin n → Jump, CentralJumps S g J ∧ Flanking J m := by
  obtain ⟨l,r,a,L,U,b,i,k,hcl,hcr,hl,hr,hinside,hL,hR,hcount,_⟩ := hb
  obtain ⟨A,hA⟩ := JumpCover.of_run hL hs
  obtain ⟨B,hB⟩ := JumpCover.of_run hR hs
  let J := Fin.append A B
  have h : JumpCover S g l r J := hA.append hB hs
  have edges (p : Fin (i+k)) : ∃ x y, CentralEdge S g x y (J p) := by
    obtain ⟨x,y,_,_,hj⟩ := h.actual p
    exact ⟨x,y,hj⟩
  have fl : Flanking J m := by
    obtain ⟨u,x,hu⟩ := hA.last
    obtain ⟨v,y,hv⟩ := hB.first
    let u' := Fin.castAdd k u
    let v' := Fin.natAdd i v
    have ha : CentralEdge S g x m (J u') := by simpa only [J,u',Fin.append_left] using hu
    have hb : CentralEdge S g m y (J v') := by simpa only [J,v',Fin.append_right] using hv
    obtain ⟨lo,hi⟩ := abs_lt.mp hm'
    refine ⟨u',v',ha.tie.inside.2,hb.tie.inside.1,?_,?_,
      ha.flank hs (by linarith [ha.tie.inside.1,ha.tie.inside.2]) lo.le,
      hb.flank hs hi.le (by linarith [hb.tie.inside.1,hb.tie.inside.2])⟩
    · intro p hp
      by_contra! hh
      have hx := ha.junction.only (J p).x
        ⟨(ha.tie.inside.1.trans hh).le,hp.le⟩ hh.ne'
      exact ((h.exact_ties _).mp ⟨p,rfl⟩).2 hx
    intro p hp
    by_contra! hh
    have hx := hb.junction.only (J p).x
      ⟨hp.le,(hh.trans hb.tie.inside.2).le⟩ hh.ne
    exact ((h.exact_ties _).mp ⟨p,rfl⟩).2 hx
  refine ⟨i+k,J,⟨by omega,?_,h.sep,?_,?_,⟨m,hm,fl⟩,?_,⟨l,r,hcl,hcr,hl,hr,hinside,h⟩⟩,fl⟩
  · intro p
    obtain ⟨_,_,hp⟩ := edges p
    exact hp.valid
  · have hmono : StrictMono (fun p => (J p).x) := by
      intro u v huv
      dsimp only
      linarith [h.sep u v huv]
    exact hmono.injective
  · intro p
    obtain ⟨_,_,hp⟩ := edges p
    exact hp.jump hs
  intro p
  obtain ⟨_,_,hp⟩ := edges p
  exact ⟨hp.left,hp.right,fun _ => hp.tie.exact_two⟩

variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]

theorem central_jumps_of_best (hx : P.map Prod.fst = Bayes.source)
    (hb : jointJ P (jointReceiver P) ≤ ENNReal.ofReal 0.16692231009566)
    (hS : ∀ x, Minimum (jointReceiver P) x (S x)) (hm : NearestZero (jointReceiver P) m) :
    ∃ n : ℕ, ∃ J : Fin n → Jump, CentralJumps S (jointReceiver P) J ∧ Flanking J m := by
  have hi := hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (by unfold Jfail; norm_num : 0 < Jfail)).mpr (by unfold Jfail; norm_num))
  obtain ⟨hl,_,_,_,hc⟩ := joint_branches hx hi
  let : IsProbabilityMeasure (P.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hg : Estimator (jointReceiver P) := (Bayes.fitted (P.map Prod.snd) measurable_id).regular
  exact central_jumps_from_branches (joint_sharp_gap hx hb) hm (hm.small hl hg) (hc S hS m hm)

theorem central_jumps_left (hx : P.map Prod.fst = Bayes.source)
    (hb : jointJ P (jointReceiver P) ≤ ENNReal.ofReal 0.16692231009566) :
    ∃ S : ℝ → ℝ, (∀ x, Minimum (jointReceiver P) x (S x)) ∧
      ∃ n : ℕ, ∃ J : Fin n → Jump, CentralJumps S (jointReceiver P) J ∧
        ∀ i, S (J i).x = (J i).l := by
  have hi := hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (by unfold Jfail; norm_num : 0 < Jfail)).mpr (by unfold Jfail; norm_num))
  obtain ⟨_,_,⟨m,hm⟩,⟨S,hS⟩,_⟩ := joint_branches hx hi
  let g := jointReceiver P
  have he (x : ℝ) : ∃ y, Minimum g x y ∧
      ∀ z, Minimum g x z → (∀ u, Minimum g x u → z ≤ u) → y = z := by
    by_cases hh : ∃ w, Minimum g x w ∧ ∀ u, Minimum g x u → w ≤ u
    · obtain ⟨w,hw,hw'⟩ := hh
      exact ⟨w,hw,fun z hz hz' => le_antisymm (hw' z hz) (hz' w hw)⟩
    exact ⟨S x,hS x,fun z hz hz' => (hh ⟨z,hz,hz'⟩).elim⟩
  choose T ht hu using he
  obtain ⟨n,J,h,_⟩ := central_jumps_of_best hx hb ht hm
  refine ⟨T,ht,n,J,h,?_⟩
  intro i
  have hl := (h.limits i).2.2
  apply hu _ _ ((hl _).mpr (.inl rfl))
  intro u hv
  rcases (hl u).mp hv with rfl|rfl
  · exact le_rfl
  exact (h.valid i).1.le

theorem central_jumps (hx : P.map Prod.fst = Bayes.source)
    (hb : jointJ P (jointReceiver P) ≤ ENNReal.ofReal 0.16692231009566) :
    ∃ S : ℝ → ℝ, (∀ x, Minimum (jointReceiver P) x (S x)) ∧
      ∃ n : ℕ, ∃ J : Fin n → Jump, CentralJumps S (jointReceiver P) J := by
  obtain ⟨S,hS,n,J,h,_⟩ := central_jumps_left hx hb
  exact ⟨S,hS,n,J,h⟩

#print axioms central_jumps_left
#print axioms CentralJumps.exact_ties
#print axioms central_jumps_of_best
#print axioms central_jumps
end MainPaper.Cross
