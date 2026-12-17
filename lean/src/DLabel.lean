import DPassing

/-! A passing draw bounds the risks of the unrounded centers. Strict
rounding error matters at the integer cutoffs 218 and 237. -/
noncomputable section
namespace AppendixD.Passing
open AppendixA AppendixB AppendixC.Source Set
set_option maxHeartbeats 1200000
variable {n : ℕ} {g : ℝ → ℝ} {Z : Family g (Fin (n+1))}
  {m : Fin (n+1) → ℝ} {d : Fin (n+1) → ℤ}

theorem first_label {i j : ℤ} {e : ℝ} (h : Direct i j e) (hs : 72 ≤ j-i)
    (hl : 0 ≤ j) (hu : j ≤ 218) : e ≤ 0.11 := by
  obtain ⟨hp,_,_,hq,hr,_⟩ := h (by omega) hl
  have hi : i ≤ 120 := by omega
  have hh := (hq hi).1
  exact hr (by omega)

theorem next_label {i j : ℤ} {e : ℝ} (h : Direct i j e)
    (hi : i ≤ 150) (hl : 0 ≤ j) (hu : j ≤ 237) : e ≤ 0.13 := by
  obtain ⟨hp,_,_,hq,_⟩ := h hi hl
  exact (hq (by omega)).2.2

theorem draw_bound {i k : ℤ} {z x ξ : ℝ} {A : Bool} (hs : Site g x A z ξ)
    (h : |(i:ℝ)/20-z| < 1/20) (hx : |x| ≤ (k:ℝ)/20) : -k ≤ i ∧ i ≤ k := by
  have hw : |z| ≤ |x| := by
    unfold Site at hs
    cases A with
    | false => simp only [Bool.false_eq_true,↓reduceIte] at hs; rw [hs.2.2.2.1]
    | true =>
      simp only [↓reduceIte] at hs
      have hu := hs.2.2.1
      rcases le_total x 0 with hl|hl
      · rw [uIcc_of_le hl] at hu
        rw [abs_of_nonpos hu.2,abs_of_nonpos hl]
        linarith [hu.1]
      rw [uIcc_of_ge hl] at hu
      rw [abs_of_nonneg hu.1,abs_of_nonneg hl]; exact hu.2
  obtain ⟨ha,hb⟩ := abs_le.mp (hw.trans hx)
  obtain ⟨hc,hd⟩ := abs_lt.mp h
  have hi : -k-1 < i := by
    exact_mod_cast (by linarith : -(k:ℝ)-1 < (i:ℝ))
  have hj : i < k+1 := by
    exact_mod_cast (by linarith : (i:ℝ) < (k:ℝ)+1)
  omega

theorem label_low (hc : Centers Z m) (hd : Draw Z m d) (x : ℝ)
    (hx : Center g x) (hu : |x| ≤ 10.90) : risk g x ≤ 0.11 := by
  obtain ⟨i,rfl⟩ := hc.inside x hx hu
  obtain ⟨ha,hb⟩ := draw_bound (k:=218) (hc.site i) (hd.near i) (by norm_num; linarith)
  rcases le_total 0 (d i) with hl|hl
  · have hi : i ≠ 0 := by
      intro he
      rw [he] at hl
      have := hd.start
      omega
    let j : Fin (n+1) := ⟨i.val-1,by omega⟩
    have hh := hd.edge j i (by have h₁ : i.val ≠ 0 := fun hv => hi (Fin.ext hv); unfold j; simp; omega)
    exact first_label hh.forward hh.sep hl hb
  have hi : i ≠ Fin.last n := by
    intro he
    rw [he] at hl
    have := hd.finish
    omega
  let j : Fin (n+1) := ⟨i.val+1,by have h₁ : i.val ≠ n := fun hv => hi (Fin.ext hv); omega⟩
  have hh := hd.edge i j rfl
  have hs := hh.sep
  exact first_label hh.backward (by omega) (by omega) (by omega)

theorem endpoints (hc : Centers Z m) (hd : Draw Z m d) :
    m 0 < -7.50 ∧ 7.50 < m (Fin.last n) := by
  have h₁ : (d 0:ℝ) ≤ -151 := by
    exact_mod_cast (by have := hd.start; omega : d 0 ≤ -151)
  have h₂ : (151:ℝ) ≤ d (Fin.last n) := by
    exact_mod_cast (by have := hd.finish; omega : 151 ≤ d (Fin.last n))
  exact ⟨hc.start (by linarith [(abs_lt.mp (hd.near 0)).1]),
    hc.finish (by linarith [(abs_lt.mp (hd.near (Fin.last n))).2])⟩
#print axioms label_low
#print axioms endpoints
end AppendixD.Passing
