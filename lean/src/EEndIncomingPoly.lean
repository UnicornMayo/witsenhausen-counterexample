import EEndPair

/-! Incoming edge bounds. Pairing about x = a-s gives a tangential
bound for the odd powers and a nonpositive fourth degree term. -/
noncomputable section
namespace AppendixE.End.Heat.Upper
open Real Set
set_option maxHeartbeats 2700000
variable {a x s t : ℝ}

def adj (a b y : ℝ) := p₃ (2*a) y-b*(2*a-y)

theorem poly₂ (ha : 3.25 ≤ a) (hu : a ≤ 3.70) (hx : 2.70 ≤ x) :
    p₂ (2*a) x ≤ 24.2+18*(x-2.70) ∧ 4*a*x-3*x^2-1 ≤ 18 := by
  have hv : 0 ≤ x^2-1 := by linarith [sq_nonneg (x-1)]
  unfold p₂
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) hv,sq_nonneg (x-2.70),
      pow_nonneg (sub_nonneg.mpr hx) 3,hx]
  linarith only [sq_nonneg (3*x-2*a),pow_le_pow_left₀ (by linarith) hu 2]

theorem poly₃ (ha : 3.25 ≤ a) (hu : a ≤ 3.70) (hx : 2.70 ≤ x) :
    p₃ (2*a) x ≤ 36+90*(x-2.70) ∧ 6*a*x^2-4*x^3-6*a ≤ 83 := by
  have hp : 0 ≤ x := by linarith
  have hv := mul_nonneg hp (show 0 ≤ x^2-3 by linarith [sq_nonneg (x-2.70)])
  have he := mul_nonneg (sub_nonneg.mpr hu) hv
  unfold p₃
  constructor
  · have h₁ := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-2.70-2.5))
    linarith only [he,h₁,pow_nonneg (sub_nonneg.mpr hx) 3,
      pow_nonneg (sub_nonneg.mpr hx) 4,hx]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg x),
    mul_nonneg (show 0 ≤ 4*x+7.4 by linarith) (sq_nonneg (x-3.70)),ha]

theorem poly₃' (hu : a ≤ 3.70) (hx : 2.70 ≤ x) (hh : x ≤ 3.40) :
    p₃ (2*a) x ≤ 85 := by
  have hp : 0 ≤ x := by linarith
  have hv := mul_nonneg hp (show 0 ≤ x^2-3 by linarith [sq_nonneg (x-2.70)])
  unfold p₃
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hv,
    mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (3.4-x)),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hh),
    pow_nonneg (sub_nonneg.mpr hh) 4,hh]

theorem incoming₂ (ha : 3.25 ≤ a) (hu : a ≤ 3.70) (hx : 2.70 ≤ x)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) :
    cond s t (fun r => p₂ (2*a) (x+r)) ≤ 2*(24.2+18*(x-2.70))+2*18*t^2 := by
  obtain ⟨h₁,h₂⟩ := poly₂ ha hu hx
  obtain ⟨hp,_,_,ho,ho'⟩ := paired hs hs' ht
  apply compare hs hs' ht (m:=p₂ (2*a) x) (n:=18) _ (by norm_num) h₁
    le_rfl (by linarith)
  have hq := mul_le_mul_of_nonneg_right hs' (mul_nonneg (sq_nonneg t) hp)
  have hr := mul_nonneg (show 0 ≤ 3*x-2*a by linarith) (mul_nonneg (sq_nonneg t) hp)
  have hh := mul_le_mul_of_nonneg_right h₂ ho
  have hj := mul_nonneg (sq_nonneg t) ho
  unfold cond p₂ total odd at *
  linarith only [hr,hq,ho',hh,hj]

theorem incoming₃ (ha : 3.25 ≤ a) (hu : a ≤ 3.70) (hx : 2.70 ≤ x) (he : x=a-s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (b : ℝ) (hb : 0 ≤ b) :
    cond s t (fun r => adj a b (x+r)) ≤
      (adj a b x+(106+b)*t^2)*total s t := by
  obtain ⟨hp,_,_,ho,ho'⟩ := paired hs hs' ht
  have h₁ : 6*a*x-6*x^2 ≤ 23 := by
    have hh : x ≤ 3.70 := by linarith
    linarith only [mul_le_mul (show a-x ≤ 1 by linarith) hh (by linarith) (by norm_num)]
  have h₂ := (poly₃ ha hu hx).2
  have hq : odd s t ≤ t^2*total s t := by
    linarith only [ho',mul_le_mul_of_nonneg_right hs' (mul_nonneg (sq_nonneg t) hp)]
  have hr := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg t) hp)
  have hh := mul_le_mul_of_nonneg_right h₂ ho
  have hj := mul_nonneg (show 0 ≤ 4*x-2*a by linarith) (mul_nonneg (sq_nonneg t) ho)
  have hk := mul_le_mul_of_nonneg_left hq hb
  have hv := mul_nonneg (sq_nonneg (t^2)) hp
  unfold cond adj p₃ total odd at *
  linarith only [hr,hq,hh,hj,hk,hv]

theorem incoming_beta (ha : 3.25 ≤ a) (hu : a ≤ 3.70) (hx : 2.70 ≤ x) (he : x=a-s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    cond s t (fun r => p₃ (2*a) (x+r)) ≤ 2*(36+90*(x-2.70))+2*106*t^2 := by
  have h := incoming₃ ha hu hx he hs hs' ht 0 le_rfl
  simp only [adj,zero_mul,sub_zero,add_zero] at h
  exact compare hs hs' ht h (by norm_num) (poly₃ ha hu hx).1 le_rfl (by linarith)

theorem incoming_relative (ha : 3.43 ≤ a) (hu : a ≤ 3.70) (hx : 2.70 ≤ x) (he : x=a-s)
    (hs : 0.33 ≤ s) (hs' : s ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    cond s t (fun r => adj a 33 (x+r)) ≤ 2*(-38)+2*160*t^2 := by
  apply compare (by linarith) hs' ht
    (incoming₃ (by linarith) hu hx he (by linarith) hs' ht 33 (by norm_num))
    (by norm_num) _ (by norm_num) (by norm_num)
  unfold adj
  linarith [poly₃' hu hx (by linarith)]

#print axioms incoming_relative
end AppendixE.End.Heat.Upper
