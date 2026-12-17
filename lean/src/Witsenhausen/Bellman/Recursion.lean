import Witsenhausen.Bellman.Graph

/-!
Theorem 4.8. A first or last site always supplies a finite option, including
when there are no incoming or outgoing edges. All infima below are real.
-/

noncomputable section
namespace Bellman.Graph

variable {V : Type*} (g : Graph V)

def fwdOffers (f : V → ℝ) (v : V) : Set ℝ :=
  insert (g.left v + g.node v) {x | ∃ u, g.link u v ∧ x = f u + g.edge u v + g.node v}

def backOffers (f : V → ℝ) (u : V) : Set ℝ :=
  insert (g.right u + g.node u) {x | ∃ v, g.link u v ∧ x = g.node u + g.edge u v + f v}

theorem fwdOffers_nonempty (f : V → ℝ) (v : V) : (g.fwdOffers f v).Nonempty :=
  ⟨_, Or.inl rfl⟩

theorem backOffers_nonempty (f : V → ℝ) (u : V) : (g.backOffers f u).Nonempty :=
  ⟨_, Or.inl rfl⟩

/-- Strip the last edge of an arbitrary prefix. A lower bound for every
one-step option bounds the cost of this prefix, even without attainment. -/
theorem fwd_recursion (hb : g.Bounds) (v : V) :
    IsGLB (g.fwdOffers g.fwd v) (g.fwd v) := by
  constructor
  · rintro _ (rfl | ⟨u,huv,rfl⟩)
    · exact (g.fwd_sub hb).1 v
    · exact (g.fwd_sub hb).2 u v huv
  intro b h
  apply (g.fwd_glb hb v).2
  rintro _ ⟨x,xs,hx,rfl,rfl⟩
  induction xs using List.reverseRecOn with
  | nil => exact h (Or.inl rfl)
  | append_singleton ys y _ =>
    obtain ⟨hy,he,_⟩ := (g.chain_append x ys y []).mp hx
    rw [endSite_append,endSite] at h
    have hc : b ≤ g.fwd (endSite x ys) + g.edge (endSite x ys) y + g.node y :=
      h (Or.inr ⟨_,he,rfl⟩)
    rw [body_append,body]
    linarith only [hc,(g.fwd_sub hb).on_path hy]

/-- The symmetric first-edge decomposition for a suffix. -/
theorem back_recursion (hb : g.Bounds) (u : V) :
    IsGLB (g.backOffers g.back u) (g.back u) := by
  constructor
  · rintro _ (rfl | ⟨v,huv,rfl⟩)
    · exact (g.back_sub hb).1 u
    · exact (g.back_sub hb).2 u v huv
  intro b h
  apply (g.back_glb hb u).2
  rintro _ ⟨xs,hx,rfl⟩
  cases xs with
  | nil =>
    rw [body,endSite,add_comm]
    exact h (Or.inl rfl)
  | cons v vs =>
    obtain ⟨huv,hv⟩ := List.isChain_cons_cons.mp hx
    have hc : b ≤ g.node u + g.edge u v + g.back v := h (Or.inr ⟨_,huv,rfl⟩)
    rw [body,endSite]
    linarith only [hc,(g.back_sub hb).on_path hv]

theorem fwd_eq_sInf (hb : g.Bounds) (v : V) : g.fwd v = sInf (g.fwdOffers g.fwd v) :=
  ((g.fwd_recursion hb v).csInf_eq (g.fwdOffers_nonempty _ _)).symm

theorem back_eq_sInf (hb : g.Bounds) (u : V) : g.back u = sInf (g.backOffers g.back u) :=
  ((g.back_recursion hb u).csInf_eq (g.backOffers_nonempty _ _)).symm

theorem fwdOffers_congr {f p : V → ℝ} (v : V) (h : ∀ u, g.link u v → f u = p u) :
    g.fwdOffers f v = g.fwdOffers p v := by
  ext x
  simp only [fwdOffers, Set.mem_insert_iff, Set.mem_ofPred_eq]
  exact or_congr_right (exists_congr fun u => and_congr_right fun e => by rw [h u e])

theorem backOffers_congr {f p : V → ℝ} (u : V) (h : ∀ v, g.link u v → f v = p v) :
    g.backOffers f u = g.backOffers p u := by
  ext x
  simp only [backOffers, Set.mem_insert_iff, Set.mem_ofPred_eq]
  exact or_congr_right (exists_congr fun v => and_congr_right fun e => by rw [h v e])

/-- The positive minimum advance gives a finite induction even for
arbitrarily many sites at the same position. -/
private theorem step_induction (z : V → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hz : ∀ x, 0 ≤ z x) {P : V → Prop}
    (step : ∀ x, (∀ y, z y + δ ≤ z x → P y) → P x) (v : V) : P v := by
  obtain ⟨n,hn⟩ := exists_nat_gt (z v / δ)
  suffices h : ∀ x, z x < (n : ℝ)*δ → P x from h v ((div_lt_iff₀ hd).mp hn)
  clear hn
  induction n with
  | zero =>
    intro x hx
    rw [Nat.cast_zero,zero_mul] at hx
    exact False.elim ((hz x).not_gt hx)
  | succ n ih =>
    intro x hx
    apply step x
    intro y hy
    apply ih y
    rw [Nat.cast_succ,add_mul,one_mul] at hx
    linarith only [hx,hy]

/-- The forward equation determines the prefix value uniquely. -/
theorem fwd_unique (hb : g.Bounds) {f : V → ℝ}
    (hf : ∀ v, f v = sInf (g.fwdOffers f v)) : f = g.fwd := by
  have hg := g.fwd_eq_sInf hb
  obtain ⟨z,a,_,δ,_,hd,_,hz,he,_⟩ := hb
  funext v
  refine step_induction (fun x => z x - a) hd (fun x => sub_nonneg.mpr (hz x).1)
    (P := fun x => f x = g.fwd x) ?_ v
  intro x ih
  have eq : g.fwdOffers f x = g.fwdOffers g.fwd x := by
    apply g.fwdOffers_congr
    intro y h
    exact ih y (by linarith only [he y x h])
  exact (hf x).trans ((congrArg sInf eq).trans (hg x).symm)

/-- The backward equation determines the suffix value uniquely. -/
theorem back_unique (hb : g.Bounds) {f : V → ℝ}
    (hf : ∀ u, f u = sInf (g.backOffers f u)) : f = g.back := by
  have hg := g.back_eq_sInf hb
  obtain ⟨z,_,b,δ,_,hd,_,hz,he,_⟩ := hb
  funext v
  refine step_induction (fun x => b - z x) hd (fun x => sub_nonneg.mpr (hz x).2)
    (P := fun x => f x = g.back x) ?_ v
  intro x ih
  have eq : g.backOffers f x = g.backOffers g.back x := by
    apply g.backOffers_congr
    intro y h
    exact ih y (by linarith only [he x y h])
  exact (hf x).trans ((congrArg sInf eq).trans (hg x).symm)

end Bellman.Graph
