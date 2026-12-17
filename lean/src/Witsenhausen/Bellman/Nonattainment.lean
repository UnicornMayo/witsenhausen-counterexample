import Witsenhausen.Bellman.Graph

namespace Bellman

/-- A bounded graph whose edge infimum is not attained. Positions range
over (0,3], and the minimum separation is one. Every prefix t ∈ (0,1]
can precede 2 → 3, and the entire path then costs exactly t. -/
theorem nonattainment :
    ∃ (g : Graph (Set.Ioc (0 : ℝ) 3)) (u v : Set.Ioc (0 : ℝ) 3),
      g.Bounds ∧ g.link u v ∧ g.edgeCosts u v = Set.Ioc 0 1 ∧
      sInf (g.edgeCosts u v) = 0 ∧ g.fwd u + g.edge u v + g.back v = 0 ∧
      sInf (g.edgeCosts u v) ∉ g.edgeCosts u v := by
  let V := Set.Ioc (0 : ℝ) 3
  let g : Graph V := { link := fun x y => x.val + 1 ≤ y.val
                       left := fun x => min x.val 1
                       node := fun _ => 0
                       edge := fun _ _ => 0
                       right := fun _ => 0 }
  let u : V := ⟨2, by norm_num [V]⟩
  let v : V := ⟨3, by norm_num [V]⟩
  have huv : g.link u v := by change (2 : ℝ) + 1 ≤ 3; norm_num
  have hb : g.Bounds := by
    refine ⟨Subtype.val, 0, 3, 1, 0, zero_lt_one, le_rfl,
      fun x => ⟨x.property.1.le, x.property.2⟩, fun _ _ h => h, ?_, ?_, ?_, ?_⟩
    · simp [g]
    · simp [g]
    · intro x
      rw [neg_zero]
      exact le_min x.property.1.le zero_le_one
    · simp [g]
  have body (x : V) (xs : List V) : g.body x xs = 0 := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => rw [Graph.body, ih]; simp [g]
  have cost (x : V) (xs : List V) : g.cost x xs = min x.val 1 := by
    rw [Graph.cost, body]; simp [g]
  have hc : g.edgeCosts u v = Set.Ioc 0 1 := by
    ext t
    constructor
    · rintro ⟨x, xs, _, _, rfl⟩
      rw [cost]
      exact ⟨lt_min x.property.1 zero_lt_one, min_le_right _ _⟩
    · rintro ⟨ht, ht'⟩
      let x : V := ⟨t, ht, by linarith⟩
      have hxu : g.link x u := by change t + 1 ≤ 2; linarith
      refine ⟨x, [u, v], .cons_cons hxu (.cons_cons huv (.singleton _)),
        ⟨[x], [], rfl⟩, ?_⟩
      rw [cost]
      exact (min_eq_left ht').symm
  have hi : sInf (g.edgeCosts u v) = 0 := by rw [hc, csInf_Ioc zero_lt_one]
  refine ⟨g, u, v, hb, huv, hc, hi, (g.edge_inf hb huv).symm.trans hi, ?_⟩
  rw [hi, hc]
  exact fun h => (lt_irrefl _ h.1)

end Bellman
