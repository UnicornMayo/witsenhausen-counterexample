import IntegerGrid
import Rays

namespace Grid
set_option maxHeartbeats 1000000

/-- The list recursion is the actual executable integer credit, including
one Euclidean division per sample, with no floor of an aggregate. -/
theorem interpolate (s : Samples) (hs : ∀ z ∈ s, 0 < z.1 ∧ 0 < z.2)
    {a b c d x y : Int} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hD : 0 < a*d-c*b)
    (hp : 0 ≤ x*d-c*y) (hq : 0 ≤ a*y-x*b) :
    let r := credit s a b
    let t := credit s c d
    (r*d-t*b)/(a*d-c*b)*x + (t*a-r*c)/(a*d-c*b)*y - (s.length:Int) ≤ credit s x y := by
  have base : (x*d-c*y) * credit s a b + (a*y-x*b) * credit s c d ≤
      (a*d-c*b) * (credit s x y + (s.length:Int)) := by
    induction s with
    | nil => simp [credit]
    | cons z s ih =>
      obtain ⟨u,v⟩ := z
      obtain ⟨hu,hv⟩ := hs (u,v) (by simp)
      have prev := ih (fun z h => hs z (List.mem_cons_of_mem _ h))
      have step := Rays.node (mul_pos ha hu) (mul_pos hb hv) (mul_pos hc hu)
        (mul_pos hd hv) (mul_pos hx hu) (mul_pos hy hv) hp hq hD (by ring) (by ring)
      simp only [credit, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int] at *
      unfold Rays.price at step
      linarith only [prev,step]
  have h₁ := mul_le_mul_of_nonneg_right
    (Int.ediv_mul_le (credit s a b*d-credit s c d*b) hD.ne') hx.le
  have h₂ := mul_le_mul_of_nonneg_right
    (Int.ediv_mul_le (credit s c d*a-credit s a b*c) hD.ne') hy.le
  apply (mul_le_mul_iff_right₀ hD).mp
  linarith only [base,h₁,h₂]

theorem cache_get (s : Samples) {j : Nat} (h : j < 2*bins+1) :
    (cache s)[j]?.getD 0 = credit s (ray j).1 (ray j).2 := by
  simp [cache, h, rayValue]

theorem estimate_table (s : Samples) (x y : Int) :
    estimate (table s) x y ≤ credit s x y := by
  unfold estimate
  generalize (if x ≤ y then (((bins:Int)*x)/y).toNat else 2*bins - (((bins:Int)*y)/x).toNat - 1) = j
  dsimp only [table]
  by_cases h : 0 < x ∧ 0 < y ∧ (s.all fun p => decide (0 < p.1 ∧ 0 < p.2)) = true ∧
    0 < (ray (j+1)).1 ∧ 0 < (ray (j+1)).2 ∧ 0 < (ray j).1 ∧ 0 < (ray j).2 ∧
    0 < (ray (j+1)).1 * (ray j).2 - (ray j).1 * (ray (j+1)).2 ∧
    0 ≤ x*(ray j).2-(ray j).1*y ∧ 0 ≤ (ray (j+1)).1*y-x*(ray (j+1)).2 ∧ j+1 < 2*bins+1
  · simp only [h]
    obtain ⟨hx,hy,hs,ha,hb,hc,hd,hD,hp,hq,hj⟩ := h
    simp only [List.all_eq_true, decide_eq_true_eq] at hs
    rw [cache_get _ hj, cache_get _ (Nat.lt_of_succ_lt hj)]
    exact interpolate s hs ha hb hc hd hx hy hD hp hq
  · simp only [h, ↓reduceIte, le_refl]

theorem estimate_grid (t : Rows) (a b : V) (x y : Int) :
    estimate (rates (make t) a b) x y ≤ credit (rates (make t) a b).samples x y := by
  simp only [rates, make, Array.getElem?_ofFn]
  split
  · exact estimate_table _ _ _
  · change estimate ⟨[],#[],false⟩ x y ≤ credit [] x y
    simp [estimate]

end Grid
