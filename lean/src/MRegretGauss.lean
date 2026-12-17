import MRegretGaussPair

/-! At most four central switches, separated by at least five.
Sort the switch positions and pair positions two steps apart. -/
noncomputable section
namespace MainPaper.Cross
open MeasureTheory Real AppendixD.Force
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

theorem gamma_ordered {n : ℕ} (f : Fin n → ℝ) (hn : n ≤ 4)
    (h : ∀ i j, i < j → 5 ≤ f j - f i) :
    (∑ i, gamma (f i)) ≤ 4*gamma 0*exp (-1/2) := by
  have hp := mul_pos (gamma_pos 0) (exp_pos (-1/2))
  have h₁ (i : Fin n) : gamma (f i) ≤ 2 * gamma 0 * exp (-1/2) := by
    have hi := gamma_pair (x:=f i) (y:=f i+10) (by linarith)
    exact (le_add_of_nonneg_right (gamma_pos _).le).trans hi
  have h₂ (i j k : Fin n) (hi : i < j) (hj : j < k) :
      gamma (f i) + gamma (f k) ≤ 2 * gamma 0 * exp (-1/2) := by
    have he : 10 ≤ f k-f i := by linarith only [h i j hi,h j k hj]
    exact gamma_pair he
  interval_cases n
  · simp only [Finset.univ_eq_empty,Finset.sum_empty]
    linarith only [hp]
  · simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    linarith only [h₁ 0,hp]
  · simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    linarith only [h₁ 0,h₁ (Fin.succ 0)]
  · simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    linarith only [h₁ (Fin.succ 0),h₂ 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))
      (by decide) (by decide)]
  · simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    linarith only [h₂ 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) (by decide) (by decide),
      h₂ (Fin.succ 0) (Fin.succ (Fin.succ 0)) (Fin.succ (Fin.succ (Fin.succ 0)))
      (by decide) (by decide)]

theorem gamma_shifted_exact {ι : Type*} [Fintype ι] (J : ι → Jump) (hc : Fintype.card ι ≤ 4)
    (h : ∀ i j, i ≠ j → 5 ≤ |(J i).x-(J j).x|) (t : ℝ) :
    (∑ i, gamma ((J i).x+t)) ≤ 4*gamma 0*exp (-1/2) := by
  classical
  let f := fun i => (J i).x+t
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra he
    have hh := h i j he
    have he' : (J i).x = (J j).x := add_right_cancel hij
    rw [he',sub_self,abs_zero] at hh
    linarith
  let s := Finset.univ.image f
  have hs : s.card = Fintype.card ι :=
    (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_univ)
  have ho (i j : Fin (Fintype.card ι)) (hij : i < j) :
      5 ≤ s.orderEmbOfFin hs j - s.orderEmbOfFin hs i := by
    have he := (s.orderEmbOfFin hs).strictMono hij
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs j)
    rw [← hx,← hy] at he ⊢
    have hn : y ≠ x := by intro a; subst y; exact lt_irrefl _ he
    rw [← abs_of_pos (sub_pos.mpr he)]
    unfold f
    rw [add_sub_add_right_eq_sub]
    exact h y x hn
  have he := gamma_ordered (s.orderEmbOfFin hs) hc ho
  have heq := Finset.sum_map Finset.univ (s.orderEmbOfFin hs).toEmbedding gamma
  rw [Finset.map_orderEmbOfFin_univ] at heq
  rw [show (∑ i, gamma ((J i).x+t)) = ∑ x ∈ s, gamma x from
    (Finset.sum_image (f:=gamma) hinj.injOn).symm,heq]
  exact he

theorem gamma_shifted {ι : Type*} [Fintype ι] (J : ι → Jump) (hc : Fintype.card ι ≤ 4)
    (h : ∀ i j, i ≠ j → 5 ≤ |(J i).x-(J j).x|) (t : ℝ) :
    (∑ i, gamma ((J i).x+t)) ≤ 0.194 :=
  (gamma_shifted_exact J hc h t).trans gamma_4.le

theorem gamma_l2 {M : ℝ} (h : (1/25:ℝ)/(2*gamma 0)*(5.34*M) < 0.000013211) :
    Real.sqrt M < 0.00321 := by
  have hp := gamma_pos 0
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h
  exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [h,gamma_peak_lt])

theorem gamma_l1 {M : ℝ} (h : (1/25:ℝ)*5.34*M^2/(2*0.194) < 0.000013211) :
    M < 0.00500 := by
  rw [div_lt_iff₀ (by norm_num)] at h
  nlinarith only [h,sq_nonneg (M-0.005)]

#print axioms gamma_shifted
#print axioms gamma_l2
#print axioms gamma_l1
end MainPaper.Cross
