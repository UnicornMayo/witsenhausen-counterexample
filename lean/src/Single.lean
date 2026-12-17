import Branches
import Domains
import FreshSound

namespace Forest
open Packed Grid

def point (i n : Nat) : V :=
  (⟨i%961,Nat.mod_lt _ (by decide)⟩,⟨n%38,Nat.mod_lt _ (by decide)⟩)

def Goal (i k n m : Nat) :=
  Packed.rowPair (point i n) (point (960-i-k) m) = true

def smallBox (B : Box) :=
  decide (B.a = B.b ∧ B.x = B.y ∧ B.l = B.u ∧ B.r = B.v) &&
    Packed.rowPair (point B.a B.l) (point (960-B.a-B.x) B.r)

def singleton (j : Nat) := Forest.call (Domains (65136+j)) fun w => smallBox (decode w)

theorem single_ok (j : Nat) (h : singleton j = true) : Cells Goal Domains (65136+j) := by
  rw [singleton,Forest.call_eq] at h
  let B := decode (Domains (65136+j))
  change smallBox B = true at h
  simp only [smallBox, Bool.and_eq_true,decide_eq_true_eq] at h
  intro i k n m _ hx
  change Has B i k n m at hx
  unfold Has at hx
  have hi : i = B.a := by omega
  have hk : k = B.x := by omega
  have hn : n = B.l := by omega
  have hm : m = B.r := by omega
  rw [hi,hk,hn,hm]
  exact h.2

theorem point_eq (a : V) : point a.1.val a.2.val = a := by
  apply Prod.ext
  · exact Fin.ext (Nat.mod_eq_of_lt a.1.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt a.2.isLt)

theorem implies_cells (H : SiteFacts)
    (s : ∀ i k n m : Nat, 2*i+k ≤ 960 → n < 38 → m < 38 →
      72 ≤ k → k < 160 → (84 ≤ k ∨ (25 ≤ n ∧ 25 ≤ m)) → Goal i k n m) : Narrow := by
  intro i j ho hl hu
  apply direct H _ _ (by omega)
  simp only [compareAt, List.all_eq_true]
  intro n _ m _
  by_cases he : ok (i,n) (j,m)
  · let k := 960-i.val-j.val
    have hs : 84 ≤ k ∨ (25 ≤ n.val ∧ 25 ≤ m.val) := by
      simp only [ok,sep] at he
      unfold k; omega
    have h := s i.val k n.val m.val (by unfold k; omega) n.isLt m.isLt
      (by unfold k; omega) (by unfold k; omega) hs
    unfold Goal at h
    rw [show 960-i.val-k = j.val by unfold k; omega] at h
    change rowPair (point (i,n).1.val (i,n).2.val)
      (point (j,m).1.val (j,m).2.val) = true at h
    rw [point_eq,point_eq,rowPair_eq] at h
    exact h
  · simp only [comparePair,he,and_false,ite_false]
#print axioms single_ok
#print axioms implies_cells
end Forest
