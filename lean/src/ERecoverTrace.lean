import ETrace
namespace AppendixE.Exact
open Sign Cheb Set
set_option maxHeartbeats 2500000
variable {p q : Raw} {f : Face} {e : Edge} {t : Z} {err k n₀ n₁ n₂ : ℕ}

theorem Check.lower (h : f.Valid e) (he : Admissible e) (hv : Verified f t)
    (hc : Check p q f t err k n₀ n₁ n₂)
    (hp : 0 < surface (f.X e.z) e.Y 0 q.rows) :
    (err:ℝ)/S + sigma e.z + mu e.z*(e.d-Ref.delta e.z)^2 < p.val (f.X e.z) e.Y := by
  have hx := Face.domain h
  have hy := he.band
  have hs : (0:ℝ) < S := by exact_mod_cast (show 0 < S by decide)
  have hq : 0 < q.val (f.X e.z) e.Y := div_pos hp hs
  have ht := tail_bound (f.X e.z) e.Y 3 p.tail q.tail
  have htail := div_le_div_of_nonneg_right (abs_le.mp ht).1 hs.le
  rw [neg_div] at htail
  have ha := (abs_le.mp (hc.first _ hx)).1
  have hb := (abs_le.mp ((abs_mul _ _).trans_le
    ((mul_le_of_le_one_right (abs_nonneg _) (bound 1 e.Y)).trans (hc.second _ hx)))).1
  have hd := (abs_le.mp ((abs_mul _ _).trans_le
    ((mul_le_of_le_one_right (abs_nonneg _) (bound 2 e.Y)).trans (hc.third _ hx)))).1
  have hsum : 1/(10:ℝ)^13 + err/(S:ℝ) + n₀/(S:ℝ) + n₁/(S:ℝ) + n₂/(S:ℝ) +
      tailError p.tail q.tail/(S:ℝ) ≤ (k:ℝ)/S := by
    have hh : (S:ℝ)+10^13*((err:ℝ)+n₀+n₁+n₂+tailError p.tail q.tail) ≤ 10^13*(k:ℝ) := by
      exact_mod_cast hc.budget
    field_simp
    linarith only [hh]
  have hi := arrange (p:=p) (q:=q) (k:=k) (t:=t) (f:=f) hx hy
  linarith only [target_id h he t,approximate h he hv,hi,hq,ha,hb,hd,hsum,htail]
#print axioms Check.lower
end AppendixE.Exact
