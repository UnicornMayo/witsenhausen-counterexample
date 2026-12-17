import DWindow
import BBridge
import Events

noncomputable section
namespace AppendixD.Passing
open AppendixA AppendixB AppendixC.Source

def Direct (i j : ℤ) (e : ℝ) : Prop :=
  i ≤ 150 → 0 ≤ j →
    117 ≤ j-i ∧ j-i ≤ 150 ∧ e ≤ 0.17 ∧
    (i ≤ 120 → 123 ≤ j-i ∧ j-i ≤ 143 ∧ e ≤ 0.13) ∧
    (i ≤ 95 → e ≤ 0.11) ∧ (i ≤ 0 → j-i ≤ 137)

structure Edge (z w : ℝ) (i j : ℤ) (a b : ℝ) : Prop where
  sep : 72 ≤ j-i
  gap : |(w-z)-((j:ℝ)-(i:ℝ))/20| < 1/20
  forward : Direct i j b
  backward : Direct (-j) (-i) a

structure Rows (x y a b : ℝ) : Prop where
  zero : x ≤ 0 → -0 ≤ y → 6.10 < y-x ∧ y-x < 7 ∧ a ≤ 0.11 ∧ b ≤ 0.11
  mid : x ≤ 4.75 → -4.75 ≤ y → 6.03 < y-x ∧ y-x < 7.35 ∧ a ≤ 0.11 ∧ b ≤ 0.11
  six : x ≤ 6 → -6 ≤ y → 6.02 < y-x ∧ y-x < 7.35 ∧ a ≤ 0.13 ∧ b ≤ 0.13
  outer : x ≤ 7.50 → -7.50 ≤ y → 5.70 < y-x ∧ y-x < 7.70 ∧ a ≤ 0.17 ∧ b ≤ 0.17

structure Centers {n : ℕ} {g : ℝ → ℝ} (Z : Family g (Fin (n+1))) (m : Fin (n+1) → ℝ) : Prop where
  site : ∀ i, Site g (m i) (Z.A i) (Z.z i) (Z.ξ i)
  centers : ∀ i, Center g (m i)
  ordered : StrictMono m
  inside : ∀ x, Center g x → |x| ≤ 10.90 → ∃ i, m i = x
  start : Z.z 0 < -7.50 → m 0 < -7.50
  finish : 7.50 < Z.z (Fin.last n) → 7.50 < m (Fin.last n)
  edge : m 0 < -7.50 → 7.50 < m (Fin.last n) → ∀ x y, Consecutive g x y →
    x ≤ 7.50 → -7.50 ≤ y → ∃ i j : Fin (n+1), i.val+1 = j.val ∧ m i = x ∧ m j = y

structure Draw {n : ℕ} {g : ℝ → ℝ} (Z : Family g (Fin (n+1))) (m : Fin (n+1) → ℝ)
    (d : Fin (n+1) → ℤ) : Prop where
  start : d 0 < -150
  finish : 150 < d (Fin.last n)
  near : ∀ i, |(d i : ℝ)/20-Z.z i| < 1/20
  edge : ∀ i j : Fin (n+1), i.val+1 = j.val →
    Edge (Z.z i) (Z.z j) (d i) (d j) (risk g (m i)) (risk g (m j))
end AppendixD.Passing
