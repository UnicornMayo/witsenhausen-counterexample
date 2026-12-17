import ESpaceGroups

/-! Apply both half-law bounds at every observation. The mean and
density changes below transport only by a translation or reflection. -/
noncomputable section
namespace AppendixE.Space
open Real Set MeasureTheory AppendixA AppendixD Bayes Force Overlap
set_option maxHeartbeats 2200000

variable {S g : ℝ → ℝ} {m b p q r z w y v : ℝ}

private theorem look_left (S : ℝ → ℝ) (y z : ℝ) :
    lk (fun x => S x-z) (y-z) = lk S y := by
  ext x
  rw [lk,lk,sub_sub_sub_cancel_right]

private theorem look_right (S : ℝ → ℝ) (y w : ℝ) :
    lk (fun x => w-S x) (w-y) = lk S y := by
  ext x
  rw [lk,lk,phi,phi,show (w-y-(w-S x))^2=(y-S x)^2 by ring]

private theorem mean_left {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hp : 0 < μ univ) (hs : Measurable S) (y z : ℝ) :
    mean μ (fun x => S x-z) (y-z) = mean μ S y-z := by
  rw [←mul_left_inj' (pos hp hs y).ne',sub_mul,mean_mul hp hs]
  simp only [mean,den,look_left]
  rw [div_mul_cancel₀ _ (show (∫ x, lk S y x ∂μ) ≠ 0 from (pos hp hs y).ne'),←integral_const_mul,
    ←integral_sub (first_int hs y) ((lk_int hs y).const_mul z)]
  exact integral_congr_ae (.of_forall (fun x => sub_mul _ _ _))

private theorem mean_right {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hp : 0 < μ univ) (hs : Measurable S) (y w : ℝ) :
    mean μ (fun x => w-S x) (w-y) = w-mean μ S y := by
  rw [←mul_left_inj' (pos hp hs y).ne',sub_mul,mean_mul hp hs]
  simp only [mean,den,look_right]
  rw [div_mul_cancel₀ _ (show (∫ x, lk S y x ∂μ) ≠ 0 from (pos hp hs y).ne'),←integral_const_mul,
    ←integral_sub ((lk_int hs y).const_mul w) (first_int hs y)]
  exact integral_congr_ae (.of_forall (fun x => sub_mul _ _ _))

theorem realized (hs : Response S g) (c : Violation S g m b p q r z w) :
    Channel S q (w-z) (L p q r) (z+(w-z)/2)
      (M q r * exp (L p q r/2) * phi ((w-z)/2)) := by
  have hpq := c.left.seg.left.trans c.left.seg.right
  have hqr := c.right.seg.left.trans c.right.seg.right
  have hq : 0 < q := by linarith only [c.cuts.2.2.1]
  have hm := M_pos hpq
  have hn := M_pos hqr
  have ha := slice_left hs c
  have hb := slice_right hs c
  have he : right r+slab q r = right q := (add_comm _ _).trans (right_split hqr.le)
  have hf := left_split hpq.le
  have hj : 2.45 ≤ (w-z)/2 := by linarith only [c.gap.1]
  have hk : (w-z)/2 ≤ 3.20 := by linarith only [c.gap.2]
  have hh := spare hj hk
  have hA := mul_pos (mul_pos hn (exp_pos (L p q r/2))) (phi_pos ((w-z)/2))
  have hB (y : ℝ) :
      mean (left q) S y-z ≤ 0.375 ∧ mean (left q) S y-z ≤ shiftBound (y-z) := by
    have hi := ha.mean_bound (y-z)
    rw [hf,mean_left (left_pos q) hs.fit.measurable] at hi
    exact hi
  have hC (y : ℝ) :
      w-mean (right q) S y ≤ 0.375 ∧ w-mean (right q) S y ≤ shiftBound (w-y) := by
    have hi := hb.mean_bound (w-y)
    rw [he,mean_right (tail_pos hq) hs.fit.measurable] at hi
    exact hi
  refine ⟨hq,hA,c.gap,⟨?_,c.ratio_upper⟩,?_,?_,?_,?_⟩
  · apply le_trans _ c.ratio_lower
    unfold ell drift
    positivity
  · intro y
    have hlog : M q r * exp (L p q r) = M p q := by
      rw [L,exp_log (div_pos hm hn),mul_div_cancel₀ _ hn.ne']
    have hi := ha.band (by linarith) hk hh.1 hA (v:=y-z) (u:=y-(z+(w-z)/2))
      (β:=(L p q r-(w-z)*(y-(z+(w-z)/2)))/2) (by ring) (by
        rw [slab_mass hpq.le]
        let k := L p q r
        let a := (w-z)/2
        rw [show M q r * exp (L p q r/2) * phi ((w-z)/2) *
            exp ((L p q r-(w-z)*(y-(z+(w-z)/2)))/2) =
            M q r * phi a * (exp (k/2) * exp ((k-(w-z)*(y-(z+(w-z)/2)))/2)) by
              unfold a k; ring,
          ←exp_add,show k/2+(k-(w-z)*(y-(z+(w-z)/2)))/2=k+a*(a-(y-z)) by unfold a; ring,
          exp_add k]
        calc
          _ = M q r * exp (L p q r) * (phi a * exp (a*(a-(y-z)))) := by rw [hlog]
          _ = _ := by unfold k; ring)
    rw [hf,den,look_left] at hi
    exact hi
  · intro y
    have hi := hb.band (by linarith) hk hh.2 hA (v:=w-y) (u:=y-(z+(w-z)/2))
      (β:=((w-z)*(y-(z+(w-z)/2))-L p q r)/2) (by ring) (by
        rw [slab_mass hqr.le]
        let k := L p q r
        let a := (w-z)/2
        rw [show M q r * exp (L p q r/2) * phi ((w-z)/2) *
            exp (((w-z)*(y-(z+(w-z)/2))-L p q r)/2) =
            M q r * phi a * (exp (k/2) * exp (((w-z)*(y-(z+(w-z)/2))-k)/2)) by
              unfold a k; ring,
          ←exp_add,show k/2+((w-z)*(y-(z+(w-z)/2))-k)/2=a*(a-(w-y)) by unfold a; ring]
        unfold a
        ring)
    rw [he,den,look_right] at hi
    exact hi
  · intro y
    unfold gap
    linarith only [(hB y).1,(hC y).1]
  intro y hnear htight
  have hp := abs_lt.mp hnear
  have hu := le_abs_self (y-(z+(w-z)/2))
  have hv := neg_le_abs (y-(z+(w-z)/2))
  have hf' := J_sum (x:=y-z) (y:=w-y) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith only [c.gap.2])
  unfold gap
  linarith only [(hB y).2,(hC y).2,hf']

#print axioms realized
end AppendixE.Space
