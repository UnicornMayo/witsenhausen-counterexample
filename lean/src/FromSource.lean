import SourceNumbers
import TiltTable

/-!
The local weight tests follow from the analytic Gaussian ratio and the
source floors. This eliminates an extra numerical assumption on all
18,278 stored weights and their neighbours.
-/
namespace Grid

theorem accurate_col {t : Rows} (ht : SourceBox.Accurate t)
    (i n : ℕ) (hi : i ≤ 480) (hn : n < 38) :
    col t n i = Tilt.vertexWeight (decide (n < 25)) (mark n) i := by
  have hv := (ht.2 n hn i hi).2
  unfold col Tilt.vertexWeight Tilt.weight
  rw [← hv]
  unfold Tilt.scale
  push_cast
  congr 1
  ring

theorem eligibility {t : Rows} (ht : SourceBox.Accurate t) : adjacentCheck t = true := by
  simp only [adjacentCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro n hn i hi
  have hi' : i ≤ 480 := by omega
  rw [accurate_col ht _ _ hi' hn,accurate_col ht (i-1) n (by omega) hn]
  let a := decide (n < 25)
  have hm : mark n ≤ 68 := by unfold mark; split_ifs <;> omega
  have h1 : |(i:ℤ)| ≤ 480 := by rw [abs_le]; omega
  have h2 : |((i-1:ℕ):ℤ)| ≤ 480 := by rw [abs_le]; omega
  have e1 := Tilt.vertex_adjacent a hm h1 h2 (by rw [abs_le]; omega)
  have e2 := Tilt.vertex_adjacent a hm h2 h1 (by rw [abs_le]; omega)
  have v := Tilt.vertex_lower a hm h1
  refine ⟨lt_of_lt_of_le (by decide : (0:ℤ)<1280) v,?_,?_⟩
  · exact_mod_cast (show 20*(Tilt.vertexWeight a (mark n) i:ℝ) ≤
        21*(Tilt.vertexWeight a (mark n) (i-1:ℕ):ℝ) by linarith only [e1])
  · exact_mod_cast (show 20*(Tilt.vertexWeight a (mark n) (i-1:ℕ):ℝ) ≤
        21*(Tilt.vertexWeight a (mark n) i:ℝ) by linarith only [e2])

theorem weights_ok [Receipts] : adjacentCheck inputs = true :=
  eligibility SourceBox.actual_source
#print axioms eligibility
end Grid
