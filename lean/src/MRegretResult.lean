import MRegretPolicy

/-! Section 6.5. The low-cost joint law can be randomized. A separate
minimizing pair serves only to identify the value of the minimum. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory Real AppendixA AppendixABCD AppendixD AppendixD.Force
set_option maxHeartbeats 2600000

def spent (P : Measure (ℝ × ℝ)) {n : ℕ} (L : Fin n → Jump) :=
  (1/25:ℝ)/(2*gamma 0) * ∑ i, (L i).size * (share P Prod.fst Prod.snd (L i))^2

def crosses (j : Jump) : Set (ℝ × ℝ) := {p | j.full p.1 p.2}

structure Conclusion (P : Measure (ℝ × ℝ)) (g : ℝ → ℝ) (opt : ℝ) {n : ℕ}
    (L : Fin n → Jump) : Prop where
  bound : refitLoss P g + spent P L ≤ (jointJ P g).toReal - opt
  gap : (jointJ P g).toReal - opt < 0.000013211
  norm : √(∑ i, (share P Prod.fst Prod.snd (L i))^2) < 0.00321
  individual : ∀ i, P.real (crosses (L i)) ≤ share P Prod.fst Prod.snd (L i) ∧
      share P Prod.fst Prod.snd (L i) < 0.00321
  total : (∑ i, share P Prod.fst Prod.snd (L i)) < 0.00500
  any_switch : P.real (⋃ i, crosses (L i)) < 0.00500

variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
  {S g U k : ℝ → ℝ} {n : ℕ} {L : Fin n → Jump}

theorem conclusion (hx : P.map Prod.fst = Bayes.source)
    (hg : Measurable g) (hb : jointJ P g ≤ ENNReal.ofReal 0.16692231009566)
    (hu : Measurable U) (hk : Measurable k) (ho : Minimizes U k)
    (hs : ∀ x, Minimum (jointReceiver P) x (S x)) (hl : CentralJumps S (jointReceiver P) L) :
    Conclusion P g (J U k).toReal L := by
  have hf := lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  have hr := (joint_refit P hg hf).1.trans_lt hf
  have h := benchmark_bounds hx hr hs hl
  obtain ⟨h₁,h₂⟩ := benchmark_budget hx hg hb hs hu hk ho
  have hc : charge P S < 0.000013211 := by linarith only [h₁,h₂,refitLoss_nonneg P g]
  have he : spent P L ≤ charge P S := h.individual.trans h.telescoping
  have hd : (∑ i, share P Prod.fst Prod.snd (L i)) < 0.00500 :=
    gamma_l1 ((h.shifted 5.34 (by norm_num) (fun i => (hl.size i).le)).trans_lt hc)
  have hd' : √(∑ i, (share P Prod.fst Prod.snd (L i))^2) < 0.00321 := by
    refine gamma_l2 (lt_of_le_of_lt ?_ (he.trans_lt hc))
    unfold spent
    rw [Finset.mul_sum _ _ (5.34:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl.size i).le (sq_nonneg _))
      (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (gamma_pos 0).le))
  refine ⟨(add_le_add_right he _).trans h₁,h₂,hd',?_,hd,
    (full_union_le P measurable_fst measurable_snd L (fun i => (hl.valid i).1)).trans_lt hd⟩
  intro i
  refine ⟨full_le P measurable_fst measurable_snd (hl.valid i).1,lt_of_le_of_lt ?_ hd'⟩
  have ht : (share P Prod.fst Prod.snd (L i))^2 ≤
      ∑ j, (share P Prod.fst Prod.snd (L j))^2 :=
    Finset.single_le_sum (f:=fun j => (share P Prod.fst Prod.snd (L j))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt_of_sq_le ht)

theorem near_optimal (hx : P.map Prod.fst = Bayes.source)
    (hg : Measurable g) (hb : jointJ P g ≤ ENNReal.ofReal 0.16692231009566)
    (hu : Measurable U) (hk : Measurable k) (ho : Minimizes U k) :
    ∃ S : ℝ → ℝ, (∀ x, Minimum (jointReceiver P) x (S x)) ∧
      ∃ n : ℕ, ∃ L : Fin n → Jump, CentralJumps S (jointReceiver P) L ∧
        (∀ i, S (L i).x = (L i).l) ∧ Conclusion P g (J U k).toReal L := by
  have hr := (joint_refit P hg (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)).1.trans hb
  obtain ⟨S,hs,n,L,hl,ht⟩ := central_jumps_left hx hr
  exact ⟨S,hs,n,L,hl,ht,conclusion hx hg hb hu hk ho hs hl⟩

theorem any_best_response (hx : P.map Prod.fst = Bayes.source)
    (hg : Measurable g) (hb : jointJ P g ≤ ENNReal.ofReal 0.16692231009566)
    (hu : Measurable U) (hk : Measurable k) (ho : Minimizes U k)
    (hs : ∀ x, Minimum (jointReceiver P) x (S x)) {m : ℝ}
    (hm : NearestZero (jointReceiver P) m) :
    ∃ n : ℕ, ∃ L : Fin n → Jump, CentralJumps S (jointReceiver P) L ∧
      Flanking L m ∧ Conclusion P g (J U k).toReal L := by
  have hr := (joint_refit P hg (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)).1.trans hb
  obtain ⟨n,L,hl,ht⟩ := central_jumps_of_best hx hr hs hm
  exact ⟨n,L,hl,ht,conclusion hx hg hb hu hk ho hs hl⟩

#print axioms near_optimal
#print axioms any_best_response
end MainPaper.Cross
