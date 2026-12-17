import EGrid

/-! Exact Kronecker substitution with signed coefficients. A packet
represents an integer polynomial of degree below n, its value at B,
an upper bound for the sum of absolute coefficients and the linear
functional it induces on arbitrary bases. No operations on a digit
array are needed to verify the resulting identities. -/
noncomputable section
namespace AppendixE.Pack
set_option maxHeartbeats 1700000
abbrev Eval := (ℕ → ℝ) → ℝ
inductive Rep (B n : ℕ) : ℤ → ℤ → Eval → Prop where
  | zero : Rep B n 0 0 (fun _ => 0)
  | atom {i : ℕ} (w : ℤ) (hi : i < n) :
      Rep B n (w*(B:ℤ)^i) |w| (fun f => w*f i)
  | add {u v m r : ℤ} {a b : Eval} (h : Rep B n u m a) (k : Rep B n v r b) :
      Rep B n (u+v) (m+r) (fun f => a f+b f)

variable {B n t : ℕ} {u v m r : ℤ} {a b : Eval}

theorem Rep.pos (h : Rep B n u m a) : 0 ≤ m := by
  induction h with
  | zero => exact le_rfl
  | atom => exact abs_nonneg _
  | add _ _ ih ik => exact add_nonneg ih ik

theorem Rep.sub (h : Rep B n u m a) (k : Rep B n v r b) :
    Rep B n (u-v) (m+r) (fun f => a f-b f) := by
  have hv : Rep B n (-v) r (fun f => -b f) := by
    induction k with
    | zero => simpa using (Rep.zero (B:=B) (n:=n))
    | atom w hi => simpa only [abs_neg,Int.cast_neg,neg_mul] using Rep.atom (B:=B) (-w) hi
    | add _ _ ih ik => simpa only [neg_add] using ih.add ik
  simpa only [sub_eq_add_neg] using h.add hv

theorem Rep.product (h : Rep B n u m a) (k : Rep B t v r b) :
    Rep B (n+t) (u*v) (m*r) (fun f => a (fun i => b (fun j => f (i+j)))) := by
  induction h with
  | zero => simpa using (Rep.zero (B:=B) (n:=n+t))
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | @atom i w hi =>
    induction k with
    | zero => simpa using (Rep.zero (B:=B) (n:=n+t))
    | add _ _ ih ik => simpa only [mul_add] using ih.add ik
    | @atom j z hj =>
      have hh := Rep.atom (B:=B) (n:=n+t) (w*z) (show i+j<n+t by omega)
      rw [abs_mul,pow_add,mul_mul_mul_comm w z] at hh
      simpa only [Int.cast_mul,mul_assoc] using hh

theorem Rep.split (h : Rep B (n+1) u m a) :
    ∃ d w s c, |d| ≤ m ∧ s ≤ m ∧ Rep B n w s c ∧
      u = d + B*w ∧ ∀ f, a f = d*f 0 + c (fun i => f (i+1)) := by
  induction h with
  | zero => exact ⟨0,0,0,_,by simp,le_rfl,Rep.zero,by simp,by simp⟩
  | @atom i w hi =>
    cases i with
    | zero => exact ⟨w,0,0,_,le_rfl,abs_nonneg _,Rep.zero,by simp,by simp⟩
    | succ i =>
      exact ⟨0,_,_,_,by simp,le_rfl,Rep.atom w (show i<n by omega),
        by rw [pow_succ];ring,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨d,w,s,c,hd,hs,hp,hu,ha⟩ := ih
    obtain ⟨e,x,q,g,he,hq,hv,hx,hg⟩ := ik
    refine ⟨d+e,w+x,s+q,_,(abs_add_le _ _).trans (add_le_add hd he),add_le_add hs hq,
      hp.add hv,by rw [hu,hx];ring,fun f => ?_⟩
    simp only [ha,hg,Int.cast_add]
    ring

theorem Rep.vanish (h : Rep B n u m a) (hz : u=0) (hm : m<B) (f : ℕ → ℝ) : a f=0 := by
  induction n generalizing u m a f with
  | zero =>
    clear hz hm
    induction h with
    | zero => rfl
    | atom _ hi => omega
    | add _ _ ih ik => simp only [ih,ik,add_zero]
  | succ n ih =>
    have hb : 0 < (B:ℤ) := h.pos.trans_lt hm
    obtain ⟨d,w,s,c,hd,hs,hp,hu,ha⟩ := h.split
    have hw : w = 0 := by
      by_contra he
      have hh : 1 ≤ |w| := by have := abs_pos.mpr he; omega
      have hl := mul_le_mul_of_nonneg_left hh hb.le
      rw [mul_one,← abs_of_pos hb,← abs_mul] at hl
      have heq : (B:ℤ)*w = -d := by linarith
      rw [heq,abs_neg,abs_of_pos hb] at hl
      omega
    have hd' : d=0 := by rw [hw,mul_zero,add_zero] at hu; exact hu.symm.trans hz
    rw [ha,hd',Int.cast_zero,zero_mul,zero_add]
    exact ih hp hw (hs.trans_lt hm) _

theorem Rep.identical (h : Rep B n u m a) (k : Rep B n v r b)
    (hv : u=v) (hm : m+r<B) (f : ℕ → ℝ) : a f=b f :=
  sub_eq_zero.mp ((h.sub k).vanish (sub_eq_zero.mpr hv) hm f)
#print axioms Rep.identical
end AppendixE.Pack
