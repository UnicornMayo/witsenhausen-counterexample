import EComplete

/-! The switch prediction depends on the position of a pair in a ray.
Only the last pair can use the terminal price. -/
noncomputable section
namespace AppendixE
open Real MeasureTheory AppendixD Ref
set_option maxHeartbeats 2200000

def Pair.predictAt (p : Pair) (e : Edge) (last : Bool) :=
  if last then p.prediction e else if 0 < e.z then p.pred e .outer else p.prediction e

variable {a : Accounting} {S g : ℝ → ℝ} {p q m z J : ℝ} {l r : List Edge} {e : Edge}

theorem Pair.insideAt (he : Physical e) (b : Pair) (last : Bool) :
    e.Box (b.predictAt e last) := by
  unfold predictAt
  split
  · exact inside he _
  split
  · exact he.predict _ _
  exact inside he _

theorem Pair.Tested.unpaid {b : Pair} (ht : b.Tested e) (he : Physical e) :
    e.base + e.penalty + e.motion (b.predictAt e false) < b.full e := by
  by_cases hz : 0 < e.z
  · have hv : e.penalty = mu e.z*e.density*(e.d-delta e.z)^2 := by
      unfold Edge.penalty pen coeff
      rw [ite_eq_left hz]
      rfl
    simp only [predictAt, Bool.false_eq_true, ↓reduceIte, hz, hv, full, hz.not_gt]
    exact (ht.face .outer ⟨hz.le,he.1.within.mean.2⟩).actual he
  simp only [predictAt, Bool.false_eq_true, ↓reduceIte, hz]
  linarith only [ht.surplus he,e.hinge_nonneg]

def Accounting.moves (a : Accounting) : List Edge → ℝ
  | [] => 0
  | e::t => e.motion ((a.pair e).predictAt e t.isEmpty) + a.moves t

theorem Accounting.moves_pos (a : Accounting) (l : List Edge) : 0 ≤ a.moves l := by
  induction l with
  | nil => simp [moves]
  | cons e t ih => rw [moves]; exact add_nonneg (motion_nonneg _ _) ih

theorem Accounting.list_bound (s : List Edge) (hp : ∀ e ∈ s, Physical e)
    (ht : ∀ e ∈ s, (a.pair e).Tested e)
    (hm : ∀ e ∈ s, e.d ≤ 6.4 →
      a.predictor.Bounded e.z e.p e.q ∧ a.predictor.Bounded e.w e.q e.s) :
    total (Edge.cost (fun _ => 0)) s + a.moves s + lastCharge s ≤ total a.raw s := by
  induction s with
  | nil => simp [moves,lastCharge]
  | cons e t ih =>
    obtain ⟨he,hp⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hu,ht⟩ := List.forall_mem_cons.mp ht
    obtain ⟨hv,hm⟩ := List.forall_mem_cons.mp hm
    specialize ih hp ht hm
    rw [total_cons,total_cons,moves]
    cases t with
    | nil =>
      simp only [total_nil,moves,lastCharge,List.isEmpty_nil,Edge.cost,Edge.net,raw]
      change e.base + (e.penalty - e.debit) + 0 + 0 +
        (e.motion ((a.pair e).prediction e) + 0) + e.hinge ≤
          (a.pair e).full e - a.predictor.error e + 0
      linarith only [hu.surplus he,he.quartic hv]
    | cons f t =>
      rw [lastCharge,List.isEmpty_cons]
      unfold Edge.cost Edge.net raw at ih ⊢
      linarith only [hu.unpaid he,he.quartic hv,ih]

#print axioms Accounting.list_bound
end AppendixE
