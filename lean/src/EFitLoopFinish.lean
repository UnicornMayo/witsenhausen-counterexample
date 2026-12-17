import EFitLoopHeat

/-! Completion of the jet computation on polynomial models.
The n+1 products and sums include the two initial terms. -/
noncomputable section
namespace AppendixE.Fit.Loop
open Real Set Series Series.Thermal
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

variable {α : Type*} {C : Relation α} {a b u v : α} {D d L ℓ : ℝ}
  {p s : ℕ → α} {n k : ℕ} {r : Caps} {c err : ℚ}

theorem Trace.heat (tr : Trace C a b p n)
    (hD : 0 < D) (hd : 0 < d)
    (hx : C a ((ℓ-L)/D)) (hy : C b ((d/D)^2-1))
    (h : r.Valid C a b p n) (he : r.Heat n k c err)
    (hf : Fold C p s n fun i x => x*center D ℓ (i+k))
    (hw : Widen C (s (n+1)) u err)
    (hs : Unary C u v (· / D^(k+1))) :
    C v (Series.heat d L k) := by
  have hp := Caps.small hx hy h he
  have hh := (hp.integrate hD hd rfl rfl).trans
    ((hp.upper (h.2.2.1 _ (tr.eval hx hy n le_rfl))
      (h.2.2.2 _ (tr.eval hx hy (n-1) (Nat.sub_le _ _)))).trans (Caps.cost tr hx hy h he))
  have ht := hs _ (hw _ (tr.sum hx hy hf) _ hh)
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ hD.ne')] using ht

#print axioms Trace.heat
end AppendixE.Fit.Loop
