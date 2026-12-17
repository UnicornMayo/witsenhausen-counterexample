import Source

/-!
A division-free comparison of cubic gains, with the endpoint switch
and the directed square-root rule of Shared.py. No root search is needed.
-/
namespace AppendixC.Source.Cubic

noncomputable def gain (p q r t : ℝ) := p*t - q*t^2 + r*t^3
noncomputable def cut (q r T : ℝ) := min T ((q-r*T)/(2*r))

lemma cut_spec {q r T : ℝ} (hr : 0 < r) (ht : 0 ≤ T) (hq : r*T ≤ q) :
    0 ≤ cut q r T ∧ cut q r T ≤ T ∧ 2*r*cut q r T ≤ q-r*T ∧
      (cut q r T = T ∨ 2*r*cut q r T = q-r*T) := by
  have hp : 0 < 2*r := by positivity
  refine ⟨le_min ht (div_nonneg (sub_nonneg.mpr hq) hp.le), min_le_left _ _, ?_, ?_⟩
  · rw [mul_comm,← le_div_iff₀ hp]
    exact min_le_right _ _
  · rcases le_total T ((q-r*T)/(2*r)) with h|h
    · exact Or.inl (min_eq_left h)
    · right
      rw [cut,min_eq_right h,mul_comm,← eq_div_iff hp.ne']

lemma endpoint {p q r T t : ℝ} (hr : 0 < r) (ht : 0 ≤ T) (hq : r*T ≤ q)
    (hp : cut q r T * (2*q-3*r*cut q r T) ≤ p) (h : t ≤ T) :
    gain p q r t ≤ gain p q r T := by
  obtain ⟨_,_,hle,hor⟩ := cut_spec hr ht hq
  have hc : 0 ≤ p - q*(T+t) + r*(T^2+T*t+t^2) := by
    rcases hor with he|he
    · rw [he] at hp hle
      nlinarith only [hp, mul_nonneg hr.le (sq_nonneg (T-t)),
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hle)]
    · nlinarith only [hp, mul_nonneg hr.le (sq_nonneg (t-cut q r T)),
        congrArg (fun z => z*(T+t-2*cut q r T)) he]
  unfold gain
  linarith only [mul_nonneg (sub_nonneg.mpr h) hc]

lemma stationary {p q r T t : ℝ} (hr : 0 < r) (ht : 0 ≤ T) (hq : r*T ≤ q)
    (hp : 0 ≤ p) (hc : p ≤ cut q r T * (2*q-3*r*cut q r T)) (h : t ≤ T) :
    let D := q^2-3*r*p
    0 ≤ D ∧ 27*r^2*gain p q r t ≤ q^3-3*q*D+2*(Real.sqrt D)^3 := by
  let D := q^2-3*r*p
  let u := Real.sqrt D
  let s := (q-u)/(3*r)
  obtain ⟨_,hm,hm',_⟩ := cut_spec hr ht hq
  have hd : (q-3*r*cut q r T)^2 ≤ D := by
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_left hc hr.le]
  have hd' := (sq_nonneg _).trans hd
  have hu : u^2 = D := Real.sq_sqrt hd'
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have h1 : q-3*r*cut q r T ≤ u := by nlinarith only [hd,hu,hu0]
  have h2 : u ≤ q := by
    have hq0 := (mul_nonneg hr.le ht).trans hq
    unfold D at hu
    nlinarith only [hu,hu0,hq0,mul_nonneg hr.le hp]
  have hs : s ≤ cut q r T := (div_le_iff₀ (by positivity : 0 < 3*r)).mpr (by linarith)
  have hs1 : 3*r*s = q-u := by
    unfold s; rw [mul_comm, ← eq_div_iff (by positivity : 3*r ≠ 0)]
  have hp1 : p = 2*q*s - 3*r*s^2 := by
    have ha : (q - 3*r*s)^2 = q^2-3*r*p := by
      rw [hs1, sub_sub_cancel]; exact hu
    apply mul_left_cancel₀ hr.ne'
    linarith only [ha]
  have hf : 0 ≤ q - r*(2*s+t) := by
    nlinarith only [hm',mul_le_mul_of_nonneg_left hs hr.le,
      mul_le_mul_of_nonneg_left h hr.le]
  have hmax : gain p q r t ≤ gain p q r s := by
    rw [hp1]
    unfold gain
    nlinarith only [mul_nonneg (sq_nonneg (t-s)) hf]
  have hval : 27*r^2*gain p q r s = q^3-3*q*D+2*u^3 := by
    rw [← hu,hp1,show u = q - 3*r*s by linarith only [hs1]]
    unfold gain
    ring
  exact ⟨hd', (mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 27*r^2)).trans_eq hval⟩

lemma up_div (a b : ℤ) (hb : 0 < b) : (a : ℝ) ≤ ((-(-a/b) : ℤ) : ℝ) * (b : ℝ) := by
  have h : a ≤ (-(-a/b)) * b := by
    rw [neg_mul]
    linarith only [Int.ediv_mul_le (-a) hb.ne']
  exact_mod_cast h

lemma root_round (x : ℕ) :
    (x : ℝ) ≤ ((1 + Nat.sqrt (x-1) : ℕ) : ℝ)^2 := by
  have h : x ≤ (1 + Nat.sqrt (x-1))^2 := by
    rw [add_comm]
    have := Nat.lt_succ_sqrt' (x-1)
    simp only [Nat.succ_eq_add_one] at this
    omega
  exact_mod_cast h

/-- The stationary formula is safe with a square-root estimate from above.
The radicand is the integer 4 * S² * D³. -/
theorem stationary_ceiling {p q r T t L c v : ℝ}
    (hr : 0 < r) (ht : 0 ≤ T) (hq : r*T ≤ q) (hp : 0 ≤ p)
    (hc : p ≤ cut q r T * (2*q-3*r*cut q r T)) (h : t ≤ T)
    (hL : 0 ≤ L) (hv : 0 ≤ v) (hsq : 4*L^2*(q^2-3*r*p)^3 ≤ v^2)
    (hdiv : L*(q^3-3*q*(q^2-3*r*p))+v ≤ c * (27*r^2)) :
    L * gain p q r t ≤ c := by
  obtain ⟨hd,hg⟩ := stationary hr ht hq hp hc h
  have hv' : 2 * L * (Real.sqrt (q^2-3*r*p))^3 ≤ v := by
    have he : (2 * L * (Real.sqrt (q^2-3*r*p))^3)^2 = 4*L^2*(q^2-3*r*p)^3 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (3:ℕ), pow_mul, Real.sq_sqrt hd]; ring
    nlinarith only [he,hsq,hv]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 27*r^2)
  linarith only [mul_le_mul_of_nonneg_left hg hL,hv',hdiv]

/-- Exact transformations defining the A and C coefficient tables.
The argument j equals 160|x-z+τ| for A and 80|x-z| for C. -/
theorem typeA (m j t : ℝ) :
    m/200 + (1.039 + 5.7*(m/200))*t^2 - (0.52 + 16*(m/200))*t^3 -
      0.08*(j/160)*t =
    m/200 - gain j (2078+57*m) (1040+160*m) t / 2000 := by
  unfold gain; ring

theorem typeC (m j t : ℝ) :
    m/200 + 0.04*t^2 + (1.031/3-m/200)*(1.5-0.5*t)*t^2 -
      0.08*(j/80)*t =
    m/200 - gain (6*j) (240+3*(1031-15*m)) (1031-15*m) t / 6000 := by
  unfold gain; ring

end AppendixC.Source.Cubic
