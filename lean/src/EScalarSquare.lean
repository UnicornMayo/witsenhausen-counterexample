import EUnit

/-! E.8 on all three closed squares. The extra spacings need only the
scalar formula. No hypothesis on the sender, switch positions or even
an admissible pair of groups enters this comparison. -/
noncomputable section
namespace AppendixE.Exact.Square
open Sign Cheb Set Ref
set_option maxHeartbeats 3000000

variable {p q : Raw} {f : Face} {e : Edge} {t : Z} {err k n₀ n₁ n₂ : ℕ}

/-- Bounds on the coordinates used by the inverse quartic estimate. -/
structure Band (e : Edge) : Prop where
  mean : e.z ∈ Icc (-3.75) 17
  gap : e.d ∈ Icc 5.67 8.26
  width : 0 < e.width
  band : e.Y ∈ Icc (-1) 1

theorem Band.small (he : Band e) : |e.z| ≤ 17 :=
  abs_le.mpr ⟨by linarith only [he.mean.1],he.mean.2⟩

theorem estimate (h : f.Valid e) (he : Band e) (hv : Verified f t) :
    |target f e.z t - delta e.z| ≤ 2/10^14 ∧ target f e.z t ∈ Icc (6.1:ℝ) 8.26 := by
  have hs : 0 < S := by decide
  have ht : |anchor f e.z t| ≤ 0.45 := by
    unfold anchor
    rw [at_cheb (Face.domain h),abs_div,Nat.abs_cast,div_le_iff₀ (by exact_mod_cast hs)]
    apply (series_bound _ _ _).trans
    have hh : (norm t:ℝ)*100 ≤ (S:ℝ)*45 := by exact_mod_cast hv.size
    linarith only [hh]
  have hh : target f e.z t = 8.26 + e.width*(anchor f e.z t-1) := by
    simp only [target,root,at_plus,at_times,at_minus,at_rat,width_eq h,anchor]
    push_cast
    ring
  have hb := valid_width h
  have hl : target f e.z t ∈ Icc (6.1:ℝ) 8.26 := by
    rw [hh]
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    have hm := mul_le_mul hb.2 (show 1-anchor f e.z t ≤ 1.45 by linarith)
      (show 0 ≤ 1-anchor f e.z t by linarith) (show (0:ℝ) ≤ 1.3 by norm_num)
    exact ⟨by linarith only [hm],by linarith only [mul_nonpos_of_nonneg_of_nonpos hb.1 (show anchor f e.z t-1 ≤ 0 by linarith)]⟩
  have hr := hv.residual _ (Face.domain h)
  rw [quartic_eq] at hr
  exact ⟨solve_root he.mean hl hr,hl⟩

theorem approximate (h : f.Valid e) (he : Band e) (hv : Verified f t) :
    mu e.z*(e.d-delta e.z)^2 ≤
    mu e.z*e.width^2*(e.Y-anchor f e.z t)^2+1/10^13 := by
  obtain ⟨ht,hl⟩ := estimate h he hv
  have hs : e.d-target f e.z t = e.width*(e.Y-anchor f e.z t) := by
    have hh : target f e.z t = 8.26 + e.width*(anchor f e.z t-1) := by
      simp only [target,root,at_plus,at_times,at_minus,at_rat,width_eq h,anchor]
      push_cast
      ring
    rw [hh,Edge.Y,mul_sub e.width ((e.d-e.center)/e.width),mul_div_cancel₀ _ he.width.ne']
    unfold Edge.width Edge.center
    ring
  have hb : |mu e.z| ≤ 0.1 := by
    have hu : 0 ≤ (e.z/17)^2 := sq_nonneg _
    have hu' : (e.z/17)^2 ≤ 1 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) he.small 2
      rw [sq_abs] at hh
      linarith only [hh]
    have hm := pow_le_one₀ (sub_nonneg.mpr hu') (sub_le_self (1:ℝ) hu) (n:=3)
    unfold mu
    exact abs_le.mpr ⟨by linarith only [pow_nonneg (sub_nonneg.mpr hu') 3],by linarith only [hm]⟩
  have ha : |(e.d-delta e.z)+(e.d-target f e.z t)| ≤ 6 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith only [hl.2,h₁,he.gap.1],
      by linarith only [hl.1,h₂,he.gap.2]⟩
  have hr := mul_le_mul (mul_le_mul hb ht (abs_nonneg _) (by norm_num))
    ha (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at hr
  rw [mul_assoc (mu _),← mul_pow,← hs]
  linarith only [(abs_le.mp hr).2]

theorem target_id (h : f.Valid e) (he : Band e) (t : Z) :
    atX (f.X e.z) (offset f t) + atX (f.X e.z) (slope f t)*e.Y +
      atX (f.X e.z) (quadratic f)*T 2 e.Y =
    sigma e.z + mu e.z*e.width^2*(e.Y-anchor f e.z t)^2 := by
  have ht : T 2 e.Y = 2*e.Y^2-1 := by
    have hh := recurrence he.band 0
    rw [zero,one he.band] at hh
    linarith only [hh]
  simp only [offset,slope,quadratic,A,at_plus,at_times,at_sq,at_rat,anchor,
    base_eq,coeff_eq,width_eq h,ht]
  push_cast
  ring

theorem lower (h : f.Valid e) (he : Band e) (hv : Verified f t)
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

end AppendixE.Exact.Square

namespace AppendixE.Exact.Loose
open Sign Sign.Loose Set
set_option maxHeartbeats 14000000
set_option maxRecDepth 60000

/- The residual witnesses in ERelaxTrace are private. Replay exactly
those three coefficient identities per face and their error sums.
The sign proofs for the reduced grids are shared with EUnit. -/
private theorem squareChecks0 : Check raw0 reduced0 .inner t0 err0 495177253654191418660
    11190 12125 5 := by
  refine ⟨?_,?_,?_,by decide +kernel⟩
  · exact fun x hx => certified (p:=R0 raw0 reduced0 .inner t0 495177253654191418660) (r:=r00) (d:=6206012467524229063395699583883069417375879807110197291966815839191040000000)
      (n:=11190) (k:=S) (by decide +kernel) (by decide) hx
  · exact fun x hx => certified (p:=R1 raw0 reduced0 .inner t0) (r:=r01) (d:=1253294236913676407867612237507967833866240000000)
      (n:=12125) (k:=S) (by decide +kernel) (by decide) hx
  · exact fun x hx => certified (p:=R2 raw0 reduced0 .inner) (r:=r02) (d:=2334442430946373209110670234091520000000)
      (n:=5) (k:=S) (by decide +kernel) (by decide) hx
theorem squareCertificate0 {e : Edge} (h : Face.Valid .inner e) (he : Square.Band e) :
    (err0:ℝ)/S + sigma e.z + mu e.z*(e.d-Ref.delta e.z)^2 <
      raw0.val (Face.X .inner e.z) e.Y :=
  Square.lower h he checked0 squareChecks0 (surface0 (Face.domain h) he.band)

private theorem squareChecks1 : Check raw1 reduced1 .outer t1 err1 497667264993677129422
    48760637234113697 91382785303939959 72492408942018569 := by
  refine ⟨?_,?_,?_,by decide +kernel⟩
  · exact fun x hx => certified (p:=R0 raw1 reduced1 .outer t1 497667264993677129422) (r:=r10) (d:=196849910421726308753890356311792418808969866738392122324418560000000)
      (n:=48760637234113697) (k:=S) (by decide +kernel) (by decide) hx
  · exact fun x hx => certified (p:=R1 raw1 reduced1 .outer t1) (r:=r11) (d:=39753522823157274030936612520591360000000)
      (n:=91382785303939959) (k:=S) (by decide +kernel) (by decide) hx
  · exact fun x hx => certified (p:=R2 raw1 reduced1 .outer) (r:=r12) (d:=4738989212889346364848209920000000)
      (n:=72492408942018569) (k:=S) (by decide +kernel) (by decide) hx
theorem squareCertificate1 {e : Edge} (h : Face.Valid .outer e) (he : Square.Band e) :
    (err1:ℝ)/S + sigma e.z + mu e.z*(e.d-Ref.delta e.z)^2 <
      raw1.val (Face.X .outer e.z) e.Y :=
  Square.lower h he checked1 squareChecks1 (surface1 (Face.domain h) he.band)

private theorem squareChecks2 : Check raw2 reduced2 .terminal t1 err2 497383463637566704335
    36343615185673756 72277760556786232 72584935944279705 := by
  refine ⟨?_,?_,?_,by decide +kernel⟩
  · exact fun x hx => certified (p:=R0 raw2 reduced2 .terminal t1 497383463637566704335) (r:=r20) (d:=196849910421726308753890356311792418808969866738392122324418560000000)
      (n:=36343615185673756) (k:=S) (by decide +kernel) (by decide) hx
  · exact fun x hx => certified (p:=R1 raw2 reduced2 .terminal t1) (r:=r21) (d:=39753522823157274030936612520591360000000)
      (n:=72277760556786232) (k:=S) (by decide +kernel) (by decide) hx
  · exact fun x hx => certified (p:=R2 raw2 reduced2 .terminal) (r:=r22) (d:=4738989212889346364848209920000000)
      (n:=72584935944279705) (k:=S) (by decide +kernel) (by decide) hx
theorem squareCertificate2 {e : Edge} (h : Face.Valid .terminal e) (he : Square.Band e) :
    (err2:ℝ)/S + sigma e.z + mu e.z*(e.d-Ref.delta e.z)^2 <
      raw2.val (Face.X .terminal e.z) e.Y :=
  Square.lower h he checked2 squareChecks2 (surface2 (Face.domain h) he.band)


end AppendixE.Exact.Loose

namespace AppendixE
open Set
set_option maxHeartbeats 3000000

theorem square_margin (f : Face) (e : Edge) (hf : f.Valid e) (he : Exact.Square.Band e) :
    tolerance + sigma e.z + mu e.z * (e.d - Ref.delta e.z)^2 <
        (Exact.raw f).val (f.X e.z) e.Y := by
  cases f with
  | inner => simpa only [tolerance,Exact.Loose.err0,Nat.cast_ofNat] using!
      Exact.Loose.squareCertificate0 hf he
  | outer => simpa only [tolerance,Exact.Loose.err1,Nat.cast_ofNat] using!
      Exact.Loose.squareCertificate1 hf he
  | terminal => simpa only [tolerance,Exact.Loose.err2,Nat.cast_ofNat] using!
      Exact.Loose.squareCertificate2 hf he

#print axioms square_margin
end AppendixE
namespace AppendixE.Fit.Compare
open Set
set_option maxHeartbeats 3000000

theorem floor_range {e : Edge} (hz : e.z ∈ Icc (-3.75) 17) :
    e.floor ∈ Icc 5.67 6.4 := by
  unfold Edge.floor
  by_cases h : e.z ≤ 0
  · rw [max_eq_right h]
    norm_num
  rw [max_eq_left (le_of_not_ge h)]
  exact ⟨by linarith only [sq_nonneg (e.z-5)],
    by linarith only [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ e.z+7 by linarith only [hz.1])]⟩

theorem coordinates (f : Face) {x y : ℝ}
    (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) :
    let e := edge f x y
    f.Valid e ∧ Exact.Square.Band e ∧ f.X e.z = x ∧ e.Y = y := by
  let e := edge f x y
  have hf : f.Valid e := by
    change sourceMean f x ∈ Icc f.lo f.hi
    cases f <;> norm_num [sourceMean,Face.lo,Face.hi] <;> constructor <;> linarith only [hx.1,hx.2]
  have hz : e.z ∈ Icc (-3.75) 17 := by
    cases f <;> simp only [Face.Valid,Face.lo,Face.hi,mem_Icc] at hf <;>
      constructor <;> linarith only [hf.1,hf.2]
  have hr := floor_range hz
  have hw : 0 < e.width := by
    unfold Edge.width
    linarith only [hr.2]
  have hd : e.d = e.center + e.width * y := by
    have hh : e.d = distance f e.z y := by
      simp only [e,edge,Edge.d,add_sub_cancel_left]
    rw [hh,distance,floor_eq hf,Edge.center,Edge.width]
    ring
  have hi : e.Y = y := by
    rw [Edge.Y,hd,add_sub_cancel_left,mul_div_cancel_left₀ _ hw.ne']
  have hg : e.d ∈ Icc 5.67 8.26 := by
    have h₀ := mul_le_mul_of_nonneg_left hy.1 hw.le
    have h₁ := mul_le_mul_of_nonneg_left hy.2 hw.le
    rw [hd]
    unfold Edge.width Edge.center at *
    exact ⟨by linarith only [h₀,hr.1],by linarith only [h₁]⟩
  refine ⟨hf,⟨hz,hg,hw,hi.symm ▸ hy⟩,?_,hi⟩
  change f.X (sourceMean f x) = x
  cases f <;> norm_num [Face.X,sourceMean,Face.lo,Face.hi] <;> ring

/-- Scalar comparison on every tested spacing, including those added
to cover the curved physical domain by a rectangle. -/
theorem scalar_square (h : GaussianComparison) (f : Face) {x y : ℝ}
    (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) :
    let e := edge f x y
    let a := triple f x y
    sigma e.z + mu e.z*(e.d - Ref.delta e.z)^2 < score e f a := by
  obtain ⟨hf,he,h₀,h₁⟩ := coordinates f hx hy
  have hm := square_margin f _ hf he
  rw [h₀,h₁] at hm
  exact lt_of_lt_of_le (by linarith only [hm]) (h f x hx y hy).2.2

#print axioms scalar_square
end AppendixE.Fit.Compare
