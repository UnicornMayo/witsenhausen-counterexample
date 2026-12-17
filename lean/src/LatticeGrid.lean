import LatticeCredit
import TiltIntegral
import RaySound

/- Exact connection to the executable Appendix C graph. -/
noncomputable section
namespace Grid
open Real Tilt AppendixC MeasureTheory

def scale : ℝ := 2000000000
lemma scale_pos : 0 < scale := by norm_num [scale]

def displacement (k : ℕ) : ℝ := (k:ℝ) / 20

def pick (t : Rows) (k j : ℕ) (n : ℤ) : ℤ :=
  readAt t (77 + 65*(k-72) + (n+32).toNat) j

/-- A one-sided assertion about the 88 × 2 × 65 entries of the supplied
array. The two columns are the masked and full likelihoods respectively. -/
def ValidSamples (t : Rows) : Prop :=
  ∀ k : ℕ, 72 ≤ k → k < 160 → ∀ j : ℕ, j < 2 → ∀ n : ℤ, -32 ≤ n → n ≤ 32 →
    0 < pick t k j n ∧
    (pick t k j n : ℝ) ≤ sample (decide (j = 0)) scale (displacement k) (n/12)

def nodes := (Finset.range 65).image (fun q : ℕ => (q:ℤ)-32)

lemma node_iff (n : ℤ) : n ∈ nodes ↔ -32 ≤ n ∧ n ≤ 32 := by
  unfold nodes
  rw [Finset.mem_image]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨q, hq, rfl⟩
    omega
  · intro hn
    exact ⟨(n+32).toNat, by omega, by omega⟩

private lemma credit_map {α : Type*} (l : List α) (u v : α → ℤ) (x w : ℤ) :
    credit (l.map (fun q => (u q, v q))) x w =
    (l.map (fun q => Rays.price (x*u q) (w*v q))).sum := by
  induction l with
  | nil => rfl
  | cons q l ih => simp only [List.map_cons, credit, List.sum_cons, ih, Rays.price]

theorem mesh_credit (t : Rows) (k m : ℕ) (x w : ℤ) :
    credit (mesh t k m).samples x w =
    Rays.credit nodes (pick t k (m%2)) (fun n => pick t k (m/2) (-n)) x w := by
  unfold mesh table
  dsimp only
  rw [credit_map]
  unfold Rays.credit nodes
  rw [Finset.sum_image (by intro i _ j _ h; dsimp at h; omega), ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [List.mem_range] at hq
  dsimp only [pick]
  rw [show ((q:ℤ)-32+32).toNat = q by omega,
    show 77 + 65*(k-72) + (-((q:ℤ)-32)+32).toNat = 77 + 65*(k-72)+64-q by omega]

theorem mesh_integral {t : Rows} (ht : ValidSamples t) {k m : ℕ} (hk : 72 ≤ k) (hk' : k < 160)
    (hm : m < 4) {x w : ℤ} (hx : 0 < x) (hw : 0 < w) :
    (credit (mesh t k m).samples x w : ℝ) ≤ scale^2 / √(2*π) *
      Tilt.credit (decide (m%2=0)) (decide (m/2=0)) (displacement k) ((x:ℝ)/scale) ((w:ℝ)/scale)
        (damp (Tilt.star (displacement k))) := by
  have hleft (n : ℤ) (hn : n ∈ nodes) :=
    ht k hk hk' (m%2) (by omega) n ((node_iff n).mp hn).1 ((node_iff n).mp hn).2
  have hright (n : ℤ) (hn : n ∈ nodes) :=
    ht k hk hk' (m/2) (by omega) (-n) (by rw [node_iff] at hn; omega)
      (by rw [node_iff] at hn; omega)
  have hd : 0 < displacement k := by unfold displacement; have : 0 < k := (by omega); positivity
  have hl : displacement k ≤ 8 := by unfold displacement; have : (k:ℝ) < 160 := (by exact_mod_cast hk'); linarith
  rw [mesh_credit]
  apply credit_to_integral _ _ scale_pos hd hl hx hw nodes
  · exact fun n hn => (hleft n hn).1
  · exact fun n hn => (hright n hn).1
  · exact fun n hn => (hleft n hn).2
  · exact fun n hn => by simpa only [Int.cast_neg, neg_div] using (hright n hn).2



def isA (v : V) := decide (v.2.val < 25)
def kind (a b : V) : ℕ := (if a.2.val < 25 then 0 else 1) + (if b.2.val < 25 then 0 else 2)

theorem rates_eq (t : Rows) (a b : V) (hk : 72 ≤ sep a b) (hk' : sep a b < 160) :
    rates (make t) a b = mesh t (sep a b) (kind a b) := by
  have hm : kind a b < 4 := by unfold kind; split_ifs <;> omega
  have he : rateIndex a b = 4*(sep a b-72) + kind a b := by unfold rateIndex kind; omega
  have hi : rateIndex a b < 352 := by omega
  have hj : 72+rateIndex a b/4 = sep a b := by omega
  have hn : rateIndex a b%4 = kind a b := by omega
  simp [rates, make, hi, hj, hn]

def rawBinary (d : Data) (a b : V) : ℤ :=
  if 160 ≤ sep a b then 0 else
    credit (rates d a b).samples (d.atV a).w (d.atV b).w

def rawSource (d : Data) (a b : V) : ℤ :=
  if 200 ≤ sep a b then right d a + right d b - empty else part d a b

def gapBinary (d : Data) (a b : V) : ℤ :=
  if key a ≤ key b then rawBinary d a b else rawBinary d b a

def gapSource (d : Data) (a b : V) : ℤ :=
  if key a ≤ key b then rawSource d a b else rawSource d b a

theorem gap_split (d : Data) (a b : V) : gap d a b = gapSource d a b + gapBinary d a b := by
  have h (x y : V) : raw d x y = rawSource d x y + rawBinary d x y := by
    unfold raw rawSource rawBinary
    split_ifs <;> omega
  unfold gap gapSource gapBinary
  split <;> exact h _ _

def normalized (d : Data) (a : V) := ((d.atV a).w : ℝ)/scale

private lemma term_nonneg (a c : Bool) (D : ℝ) {x w : ℤ} (hx : 0 < x) (hw : 0 < w) :
    0 ≤ scale^2 / √(2*π) * Tilt.credit a c D ((x:ℝ)/scale) ((w:ℝ)/scale)
      (damp (Tilt.star D)) := by
  have hp := scale_pos
  refine mul_nonneg (by positivity) (integral_nonneg (fun y => ?_))
  unfold binary harmonic density
  positivity

theorem rawBinary_integral {t : Rows} (ht : ValidSamples t) (a b : V)
    (hk : 72 ≤ sep a b) (hx : 0 < ((make t).atV a).w) (hw : 0 < ((make t).atV b).w) :
    (rawBinary (make t) a b:ℝ) ≤ scale^2 / √(2*π) * Tilt.credit (isA a) (isA b)
      (displacement (sep a b)) (normalized (make t) a) (normalized (make t) b)
        (damp (Tilt.star (displacement (sep a b)))) := by
  unfold rawBinary normalized
  split
  · rw [Int.cast_zero]
    exact term_nonneg _ _ _ hx hw
  · rename_i h
    have hm : kind a b < 4 := by unfold kind; split_ifs <;> omega
    have hl : decide (kind a b%2=0) = isA a := by
      unfold kind isA; split_ifs <;> simp_all
    have hr : decide (kind a b/2=0) = isA b := by
      unfold kind isA; split_ifs <;> simp_all
    rw [rates_eq t a b hk (by omega)]
    simpa only [hl, hr] using mesh_integral ht hk (by omega) hm hx hw

theorem reverse_integral (a c : Bool) (D x w : ℝ) :
    Tilt.credit c a D w x (damp (Tilt.star D)) =
    Tilt.credit a c D x w (damp (Tilt.star D)) := by
  unfold Tilt.credit
  rw [← integral_neg_eq_self (fun y => binary c a D w x (damp (Tilt.star D) y) y)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [binary, harmonic, damp, neg_sq, neg_neg]
  rw [mul_comm (w*_), add_comm (w*_)]

theorem gapBinary_integral {t : Rows} (ht : ValidSamples t) (a b : V)
    (hk : 72 ≤ sep a b) (hx : 0 < ((make t).atV a).w) (hw : 0 < ((make t).atV b).w) :
    (gapBinary (make t) a b:ℝ) ≤ scale^2 / √(2*π) * Tilt.credit (isA a) (isA b)
      (displacement (sep a b)) (normalized (make t) a) (normalized (make t) b)
        (damp (Tilt.star (displacement (sep a b)))) := by
  unfold gapBinary
  split
  · exact rawBinary_integral ht a b hk hx hw
  · have hs : sep b a = sep a b := by simp [sep, Nat.add_comm]
    have h := rawBinary_integral ht b a (by omega) hw hx
    rw [hs, reverse_integral] at h
    exact h



variable {ι κ : Type*} {R : Draw ι} {Q : Law κ}

/-- One genuine gap under a common location draw and independent mark law.
The left and reflected right endpoints may interchange order in the integer
checker. The conclusion compares its exact integer credit to the true,
undamped Gaussian pair cost. -/
theorem transfer_binary {t : Rows} (ht : ValidSamples t) (a c : Bool)
    (W V : Endpoint R Q) (L H : κ → ι → Grid.V) {d : ℝ} (hd : 1/10 < d)
    (hdraw : ∀ j ∈ Q.s, ∀ i ∈ R.s,
      72 ≤ sep (L j i) (H j i) ∧ displacement (sep (L j i) (H j i)) = d + R.z i ∧
      isA (L j i) = a ∧ isA (H j i) = c ∧
      normalized (make t) (L j i) = W.w j i ∧ normalized (make t) (H j i) = V.w j i) :
    avg R Q (fun j i => (gapBinary (make t) (L j i) (H j i) : ℝ)) ≤
      Tilt.credit a c d (avg R Q W.w) (avg R Q V.w) (fun _ => 0) * (scale^2 / √(2*π)) := by
  have hn (b : Grid.V) (h : 0 < normalized (make t) b) : 0 < ((make t).atV b).w := by
    unfold normalized at h
    have hp : 0 < (((make t).atV b).w:ℝ) := by simpa using (lt_div_iff₀ scale_pos).mp h
    exact Int.cast_pos.mp hp
  apply le_trans _ (mul_le_mul_of_nonneg_right (credit_transfer W V hd a c) (by positivity))
  rw [← avg_mul]
  apply avg_mono
  intro j hj i hi
  obtain ⟨hk, he, ha, hc, hw, hv⟩ := hdraw j hj i hi
  have hl : 0 < normalized (make t) (L j i) := hw.symm ▸ W.positive hj hi
  have hr : 0 < normalized (make t) (H j i) := hv.symm ▸ V.positive hj hi
  have hb := gapBinary_integral ht (L j i) (H j i) hk (hn _ hl) (hn _ hr)
  rw [he, ha, hc, hw, hv, mul_comm] at hb
  exact hb

end Grid

namespace AppendixC
open Real Tilt

theorem sample_reciprocal (a : Bool) {d : ℝ} (hd : 0 < d) (S y : ℝ) :
    sample a S d y = (20000*S*d^2)/(20001*12) / √(2*π) /
      (exp (damp (Tilt.star d) y + (d/2+y)^2/2) +
        if a then exp (damp (Tilt.star d) y + 5 - (d/2+y)^2/2) else 0) := by
  rw [sample_formula a hd]
  have he (A z : ℝ) : exp (A+z^2/2) + (if a then exp (A+5-z^2/2) else 0) =
      exp (A+z^2/2) * (1 + mask a * exp (-z^2)) := by
    cases a
    · simp [mask]
    · simp only [mask, ↓reduceIte, mul_add, mul_one, ← exp_add]
      ring_nf
  rw [he, exp_add, exp_neg, neg_div, exp_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end AppendixC
