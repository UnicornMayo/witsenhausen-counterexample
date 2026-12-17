import EFitLoop

/-! End-of-loop allowances for normalized Gaussian interval moments.
The allowance test is entirely rational. It only reads four norm
bounds, including the last two values of the recurrence. -/
noncomputable section
namespace AppendixE.Fit.Loop
open Real Set Series Series.Thermal
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {α : Type*} {C : Relation α} {a b u v t : α} {x y z w d : ℝ}
  {p s : ℕ → α} {n k : ℕ}

structure Caps where
  A : ℚ
  B : ℚ
  last : ℚ
  old : ℚ

def Caps.Valid (r : Caps) (C : Relation α) (a b : α) (p : ℕ → α) (n : ℕ) :=
  Bounded C a r.A ∧ Bounded C b r.B ∧
  Bounded C (p n) r.last ∧ Bounded C (p (n-1)) r.old

def Caps.Moment (r : Caps) (n : ℕ) (err : ℚ) :=
  0 < n ∧ 0 ≤ err ∧
    (r.A+r.B)*r.last + r.B*r.old ≤ err*((n:ℚ)+1-r.A-r.B)

instance (r : Caps) (n : ℕ) (err : ℚ) : Decidable (r.Moment n err) := by
  unfold Caps.Moment;infer_instance

variable {r : Caps} {err : ℚ}

theorem Caps.allow (tr : Trace C a b p n) (hx : C a x) (hy : C b y)
    (h : r.Valid C a b p n) (he : r.Moment n err) :
    Allow x y (P x y) n err := by
  have ha := h.1 _ hx
  have hb := h.2.1 _ hy
  have hh := h.2.2.1 _ (tr.eval hx hy n le_rfl)
  have hj := h.2.2.2 _ (tr.eval hx hy (n-1) (Nat.sub_le _ _))
  have hp : prev (P x y) n=P x y (n-1) := by
    have hn := he.1
    cases n with
    | zero => omega
    | succ n => rfl
  have he' : ((r.A:ℝ)+r.B)*r.last+r.B*r.old ≤ (err:ℝ)*((n:ℝ)+1-r.A-r.B) := by
    exact_mod_cast he.2.2
  have hb' := (abs_nonneg _).trans hb
  rw [Allow,hp]
  refine le_trans (add_le_add
    (mul_le_mul (add_le_add ha hb) hh (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans ha) hb'))
    (mul_le_mul hb hj (abs_nonneg _) hb')) (he'.trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) (by exact_mod_cast he.2.1)

def momTerm (k i : ℕ) (x : ℝ) := x/((i:ℝ)+k+1)
def momCost (err : ℚ) (n k : ℕ) := err/((n:ℚ)+k+2)

theorem Trace.interval (tr : Trace C a b p n) (hx : C a x) (hy : C b y)
    (h : r.Valid C a b p n) (he : r.Moment n err)
    (hf : Fold C p s n (momTerm k))
    (hw : Widen C (s (n+1)) u (momCost err n k)) :
    C u (∫ t in (0:ℝ)..1, expo x y t*t^k) := by
  apply hw _ (tr.sum hx hy hf)
  simpa only [momCost,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,
    momTerm,value] using eval_bound (recurrence x y n) (by exact_mod_cast he.2.1)
      (Caps.allow tr hx hy h he) k

theorem Trace.moment (tr : Trace C a b p n) (hx : C a (lin w d)) (hy : C b (sq d))
    (h : r.Valid C a b p n) (he : r.Moment n err)
    (hf : Fold C p s n (momTerm k))
    (hw : Widen C (s (n+1)) u (momCost err n k))
    (hs : C v (Series.scale z w d k)) (hm : Binary C v u t (· * ·)) :
    C t (Series.term z w d k) := by
  rw [normalize]
  exact hm _ hs _ (tr.interval hx hy h he hf hw)

theorem shifted_sum {v s : ℕ → α} {M : ℕ → ℝ} {h k : ℝ} {i : ℕ}
    (hm : ∀ j, j ≤ i → C (v j) (M j))
    (hf : Fold C v s i (fun j x => (i.choose j:ℝ)*x*(-h)^(i-j)))
    (hk : Unary C (s (i+1)) u (· * k^i)) :
    C u (shift M h k i) :=
  hk _ (hf.eval hm)

theorem assemble {v s : ℕ → α} {i : ℕ}
    (hm : ∀ j, j ≤ i → C (v j) (Series.term z w d j))
    (hf : Fold C v s i (fun j x => (i.choose j:ℝ)*x*(-(z-w))^(i-j))) :
    C (s (i+1)) (moments z w d i) := by
  rw [Series.assemble,shift,one_pow,mul_one]
  exact hf.eval hm

#print axioms Trace.interval
#print axioms Trace.moment
#print axioms assemble
end AppendixE.Fit.Loop
