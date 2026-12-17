import MiddleCheck

/-! A scalar criterion for a family of pairwise lower bounds.
For each coordinate q, bound(q) is a lower bound on every endpoint cost
at a coordinate no larger than q. A separate cut handles the failure
test, which is only imposed on the indicated subinterval. -/

namespace Middle

def Good (p : Profile) (i q : Nat) (cost demand : Int) : Prop :=
  (p.bound q:Int) ≤ cost ∧
  (p.total:Int)+demand ≤ cost+p.bound (p.limit-q) ∧
  (i ≤ 630 → (p.cut:Int) ≤ cost ∧
    (p.total:Int)+threshold ≤ cost+(max p.cut (p.bound (p.limit-q)):Nat))

theorem checked_good {p : Profile} {i q c f d g : Nat}
    (h : endpoint p i q c f d g = true) : Good p i q ((c:Int)-f) ((d:Int)-g) := by
  simp only [endpoint, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  unfold Good
  omega

theorem decreasing {p : Profile} (hp : ordered p = true)
    {q r : Nat} (h : q ≤ r) (hr : r ≤ p.limit) : p.bound r ≤ p.bound q := by
  induction r with
  | zero => rw [show q = 0 by omega]; exact Nat.le_refl _
  | succ r ih =>
    rcases Nat.lt_or_eq_of_le h with hl|hl
    · have hn := List.all_eq_true.mp hp r (List.mem_range.mpr hr)
      exact Nat.le_trans (Nat.le_of_ble_eq_true hn) (ih (by omega) (by omega))
    · exact hl ▸ Nat.le_refl _

theorem Good.push {p : Profile} {i j q r : Nat} {x y d e : Int}
    (h : Good p i q x d) (h' : Good p j r y e)
    (hp : ordered p = true) (hqr : q+r ≤ p.limit) :
    d ≤ x+y-p.total ∧
    (i ≤ 630 → j ≤ 630 → (threshold:Int) ≤ x+y-p.total) := by
  have hb := decreasing hp (show r ≤ p.limit-q by omega) (by omega)
  obtain ⟨_,hd,hi⟩ := h
  obtain ⟨hy,_,hj⟩ := h'
  refine ⟨by omega,fun ha hb' => ?_⟩
  obtain ⟨_,ha'⟩ := hi ha
  have hc := (hj hb').1
  omega

theorem Good.pair {p : Profile} {i j q r : Nat} {x y d e : Int}
    (h : Good p i q x d) (h' : Good p j r y e)
    (hp : ordered p = true) (hqr : q+r ≤ p.limit) :
    d ≤ x+y-p.total ∧ e ≤ x+y-p.total ∧
    (i ≤ 630 → j ≤ 630 → (threshold:Int) ≤ x+y-p.total) := by
  have hl := h.push h' hp hqr
  have hr := h'.push h hp (by omega)
  exact ⟨hl.1, by rw [Int.add_comm x y];exact hr.1, hl.2⟩

end Middle
