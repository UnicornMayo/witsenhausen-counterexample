import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Bellman comparison for arbitrary sets of sites

The site type need not be finite. A nonempty path consists of a first site
`u` and a list `us` of subsequent sites, with `(u :: us).IsChain g.link`.
Singletons are always admissible. There is no assumption of attainment.
-/

noncomputable section

namespace Bellman

structure Graph (V : Type*) where
  link : V → V → Prop
  node : V → ℝ
  edge : V → V → ℝ
  left : V → ℝ
  right : V → ℝ

variable {V : Type*}

/-- Last site of a nonempty path. -/
def endSite (u : V) : List V → V
  | [] => u
  | v :: vs => endSite v vs

namespace Graph

variable (g : Graph V)

/-- Sum of all site and edge costs, omitting both exterior integrals. -/
def body (u : V) : List V → ℝ
  | [] => g.node u
  | v :: vs => g.node u + g.edge u v + body v vs

def cost (u : V) (us : List V) : ℝ :=
  g.left u + g.body u us + g.right (endSite u us)

/-- Bounded positions, positive separation, and uniform lower cost bounds.
Upper cost bounds are unnecessary. -/
def Bounds : Prop :=
  ∃ (z : V → ℝ) (a b δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧
    (∀ u, a ≤ z u ∧ z u ≤ b) ∧ (∀ u v, g.link u v → z u + δ ≤ z v) ∧
    (∀ u, -K ≤ g.node u) ∧ (∀ u v, g.link u v → -K ≤ g.edge u v) ∧
    (∀ u, -K ≤ g.left u) ∧ (∀ u, -K ≤ g.right u)

def fwdCosts (v : V) : Set ℝ :=
  {c | ∃ u us, (u :: us).IsChain g.link ∧ endSite u us = v ∧ c = g.left u + g.body u us}

def backCosts (u : V) : Set ℝ :=
  {c | ∃ us, (u :: us).IsChain g.link ∧ c = g.body u us + g.right (endSite u us)}

def fwd (v : V) : ℝ := sInf (g.fwdCosts v)
def back (u : V) : ℝ := sInf (g.backCosts u)

def FwdSub (f : V → ℝ) : Prop :=
  (∀ v, f v ≤ g.left v + g.node v) ∧
    ∀ u v, g.link u v → f v ≤ f u + g.edge u v + g.node v

def BackSub (f : V → ℝ) : Prop :=
  (∀ u, f u ≤ g.right u + g.node u) ∧
    ∀ u v, g.link u v → f u ≤ g.node u + g.edge u v + f v

def startCosts (u : V) : Set ℝ :=
  {c | ∃ us, (u :: us).IsChain g.link ∧ c = g.cost u us}

def endCosts (v : V) : Set ℝ :=
  {c | ∃ u us, (u :: us).IsChain g.link ∧ endSite u us = v ∧ c = g.cost u us}

/-- Costs of paths in which the two specified sites are consecutive. -/
def edgeCosts (u v : V) : Set ℝ :=
  {c | ∃ x xs, (x :: xs).IsChain g.link ∧ List.IsInfix [u, v] (x :: xs) ∧ c = g.cost x xs}

section Split

variable (x : V) (xs : List V) (v : V) (vs : List V)

theorem endSite_append : endSite x (xs ++ v :: vs) = endSite v vs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

theorem body_append :
    g.body x (xs ++ v :: vs) = g.body x xs + g.edge (endSite x xs) v + g.body v vs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append, body, ih, body, endSite]
    ring

theorem chain_append :
    (x :: (xs ++ v :: vs)).IsChain g.link ↔
    (x :: xs).IsChain g.link ∧ g.link (endSite x xs) v ∧ (v :: vs).IsChain g.link := by
  induction xs generalizing x with
  | nil => simp [endSite]
  | cons y ys ih =>
    rw [List.cons_append, List.isChain_cons_cons, ih, List.isChain_cons_cons, endSite, and_assoc]

private theorem ends_in_last : ∃ s, x :: xs = s ++ [endSite x xs] := by
  induction xs generalizing x with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨s, hs⟩ := ih y
    exact ⟨x :: s, congrArg (x :: ·) hs⟩

theorem infix_split (u : V) :
    List.IsInfix [u, v] (x :: xs) ↔
      ∃ ys zs, xs = ys ++ v :: zs ∧ endSite x ys = u := by
  constructor
  · rintro ⟨s, t, hs⟩
    cases s with
    | nil =>
      change u :: v :: t = x :: xs at hs
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      exact ⟨[], t, rfl, rfl⟩
    | cons y ys =>
      rw [List.append_assoc] at hs
      change y :: (ys ++ u :: v :: t) = x :: xs at hs
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      exact ⟨ys ++ [u], t, by simp, endSite_append y ys u []⟩
  · rintro ⟨ys, zs, rfl, rfl⟩
    obtain ⟨s, hs⟩ := ends_in_last x ys
    refine ⟨s, zs, ?_⟩
    calc
      s ++ [endSite x ys, v] ++ zs = (s ++ [endSite x ys]) ++ v :: zs := by simp
      _ = x :: (ys ++ v :: zs) := by rw [← hs, List.cons_append]

end Split

/-! ## Finite values from affine subsolutions -/

variable {g : Graph V} {u v : V} {us : List V} {f : V → ℝ}

/-- Telescope the forward inequalities from an arbitrary entering value. -/
theorem FwdSub.on_path (hf : g.FwdSub f) (h : (u :: us).IsChain g.link) :
    f (endSite u us) ≤ g.left u + g.body u us := by
  suffices aux : f (endSite u us) ≤ f u - g.node u + g.body u us by
    linarith only [aux, hf.1 u]
  induction us generalizing u with
  | nil => simp [body, endSite]
  | cons x xs ih =>
    obtain ⟨hux, hxs⟩ := List.isChain_cons_cons.mp h
    rw [endSite, body]
    linarith only [hf.2 u x hux, ih hxs]

theorem BackSub.on_path (hf : g.BackSub f) (h : (u :: us).IsChain g.link) :
    f u ≤ g.body u us + g.right (endSite u us) := by
  induction us generalizing u with
  | nil =>
    rw [body, endSite, add_comm]
    exact hf.1 u
  | cons x xs ih =>
    obtain ⟨hux, hxs⟩ := List.isChain_cons_cons.mp h
    rw [body, endSite]
    linarith only [hf.2 u x hux, ih hxs]

/-- The slope pays for one site and one edge per step in either direction. -/
theorem Bounds.affine (hb : g.Bounds) :
    ∃ p q, g.FwdSub p ∧ g.BackSub q := by
  obtain ⟨z, a, b, δ, K, hδ, hK, hz, hstep, hn, he, hl, hr⟩ := hb
  let m := (2 * K) / δ
  have hm : 0 ≤ m := div_nonneg (by linarith only [hK]) hδ.le
  have hpay : m * δ = 2 * K := div_mul_cancel₀ _ hδ.ne'
  refine ⟨fun u => -2*K - m*(z u - a), fun u => -2*K - m*(b - z u), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro u
    linarith only [mul_le_mul_of_nonneg_left (hz u).1 hm, hn u, hl u]
  · intro u v h
    linarith only [mul_le_mul_of_nonneg_left (hstep u v h) hm, hpay, he u v h, hn v]
  · intro u
    linarith only [mul_le_mul_of_nonneg_left (hz u).2 hm, hn u, hr u]
  · intro u v h
    linarith only [mul_le_mul_of_nonneg_left (hstep u v h) hm, hpay, he u v h, hn u]

variable (g)

theorem fwd_nonempty (v : V) : (g.fwdCosts v).Nonempty :=
  ⟨_, v, [], List.IsChain.singleton _, rfl, rfl⟩

theorem back_nonempty (u : V) : (g.backCosts u).Nonempty :=
  ⟨_, [], List.IsChain.singleton _, rfl⟩

theorem fwd_glb (hb : g.Bounds) (v : V) : IsGLB (g.fwdCosts v) (g.fwd v) := by
  refine isGLB_csInf (g.fwd_nonempty v) ?_
  obtain ⟨p, _, hp, _⟩ := hb.affine
  refine ⟨p v, ?_⟩
  rintro _ ⟨x, xs, h, rfl, rfl⟩
  exact hp.on_path h

theorem back_glb (hb : g.Bounds) (u : V) : IsGLB (g.backCosts u) (g.back u) := by
  refine isGLB_csInf (g.back_nonempty u) ?_
  obtain ⟨_, q, _, hq⟩ := hb.affine
  refine ⟨q u, ?_⟩
  rintro _ ⟨xs, h, rfl⟩
  exact hq.on_path h

/-! ## Greatest subsolutions of the two Bellman inequalities -/

/-- Extend every prefix by one edge, then take the greatest lower bound. -/
theorem fwd_sub (hb : g.Bounds) : g.FwdSub g.fwd := by
  constructor
  · intro v
    exact (g.fwd_glb hb v).1 ⟨v, [], List.IsChain.singleton v, rfl, rfl⟩
  · intro u v h
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply (g.fwd_glb hb u).2
    rintro _ ⟨x, xs, hx, rfl, rfl⟩
    have hc := (g.chain_append x xs v []).2 ⟨hx, h, List.IsChain.singleton v⟩
    have hlow : g.fwd v ≤ g.left x + g.body x (xs ++ [v]) :=
      (g.fwd_glb hb v).1 ⟨x, xs ++ [v], hc, endSite_append x xs v [], rfl⟩
    rw [body_append, body] at hlow
    linarith only [hlow]

theorem back_sub (hb : g.Bounds) : g.BackSub g.back := by
  constructor
  · intro u
    rw [add_comm]
    exact (g.back_glb hb u).1 ⟨[], List.IsChain.singleton u, rfl⟩
  · intro u v h
    rw [← sub_le_iff_le_add']
    apply (g.back_glb hb v).2
    rintro _ ⟨vs, hv, rfl⟩
    have hlow : g.back u ≤ g.body u (v :: vs) + g.right (endSite u (v :: vs)) :=
      (g.back_glb hb u).1 ⟨v :: vs, List.IsChain.cons_cons h hv, rfl⟩
    rw [body, endSite] at hlow
    linarith only [hlow]

theorem fwd_greatest (hb : g.Bounds) : IsGreatest {f | g.FwdSub f} g.fwd := by
  refine ⟨g.fwd_sub hb, ?_⟩
  intro f hf v
  apply (g.fwd_glb hb v).2
  rintro _ ⟨x, xs, hx, rfl, rfl⟩
  exact FwdSub.on_path hf hx

theorem back_greatest (hb : g.Bounds) : IsGreatest {f | g.BackSub f} g.back := by
  refine ⟨g.back_sub hb, ?_⟩
  intro f hf u
  apply (g.back_glb hb u).2
  rintro _ ⟨xs, hx, rfl⟩
  exact BackSub.on_path hf hx

/-! ## Infima with one endpoint or one consecutive pair fixed -/

theorem start_glb (hb : g.Bounds) (u : V) :
    IsGLB (g.startCosts u) (g.left u + g.back u) := by
  constructor
  · rintro _ ⟨us, h, rfl⟩
    rw [cost, add_assoc]
    exact add_le_add_right ((g.back_sub hb).on_path h) _
  · intro b h
    rw [← sub_le_iff_le_add']
    apply (g.back_glb hb u).2
    rintro _ ⟨us, hc, rfl⟩
    rw [sub_le_iff_le_add', ← add_assoc]
    exact h ⟨us, hc, rfl⟩

theorem end_glb (hb : g.Bounds) (v : V) :
    IsGLB (g.endCosts v) (g.fwd v + g.right v) := by
  constructor
  · rintro _ ⟨x, xs, h, rfl, rfl⟩
    exact add_le_add_left ((g.fwd_sub hb).on_path h) _
  · intro b h
    rw [← sub_le_iff_le_add]
    apply (g.fwd_glb hb v).2
    rintro _ ⟨x, xs, hc, rfl, rfl⟩
    rw [sub_le_iff_le_add]
    exact h ⟨x, xs, hc, rfl, rfl⟩

/-- Exact factorization of the cost set. Neither half of the path places
any additional restriction on the other half. -/
theorem mem_edgeCosts (huv : g.link u v) {c : ℝ} :
    c ∈ g.edgeCosts u v ↔ ∃ a ∈ g.fwdCosts u, ∃ b ∈ g.backCosts v,
      c = a + g.edge u v + b := by
  constructor
  · rintro ⟨x, xs, h, hi, rfl⟩
    obtain ⟨ys, zs, rfl, rfl⟩ := (infix_split x xs v u).mp hi
    obtain ⟨hy, _, hz⟩ := (g.chain_append x ys v zs).mp h
    refine ⟨_, ⟨x, ys, hy, rfl, rfl⟩, _, ⟨zs, hz, rfl⟩, ?_⟩
    rw [cost, body_append, endSite_append]
    ring
  · rintro ⟨_, ⟨x, ys, hy, rfl, rfl⟩, _, ⟨zs, hz, rfl⟩, rfl⟩
    refine ⟨x, ys ++ v :: zs, (g.chain_append x ys v zs).mpr ⟨hy, huv, hz⟩,
      (infix_split x _ v _).mpr ⟨ys, zs, rfl, rfl⟩, ?_⟩
    rw [cost, body_append, endSite_append]
    ring

/-- Taking the greatest lower bound twice avoids choosing any minimizers. -/
theorem edge_glb (hb : g.Bounds) (huv : g.link u v) :
    IsGLB (g.edgeCosts u v) (g.fwd u + g.edge u v + g.back v) := by
  constructor
  · intro c hc
    obtain ⟨a, ha, b, hb', rfl⟩ := (g.mem_edgeCosts huv).mp hc
    exact add_le_add (add_le_add_left ((g.fwd_glb hb u).1 ha) _) ((g.back_glb hb v).1 hb')
  · intro t ht
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply (g.fwd_glb hb u).2
    intro a ha
    rw [sub_le_iff_le_add, sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply (g.back_glb hb v).2
    intro b hb'
    rw [sub_le_iff_le_add']
    exact ht ((g.mem_edgeCosts huv).mpr ⟨a, ha, b, hb', rfl⟩)

theorem start_inf (hb : g.Bounds) (u : V) :
    sInf (g.startCosts u) = g.left u + g.back u :=
  (g.start_glb hb u).csInf_eq ⟨_, [], List.IsChain.singleton u, rfl⟩

theorem end_inf (hb : g.Bounds) (v : V) :
    sInf (g.endCosts v) = g.fwd v + g.right v :=
  (g.end_glb hb v).csInf_eq ⟨_, v, [], List.IsChain.singleton v, rfl, rfl⟩

theorem edge_inf (hb : g.Bounds) (huv : g.link u v) :
    sInf (g.edgeCosts u v) = g.fwd u + g.edge u v + g.back v := by
  obtain ⟨a, ha⟩ := g.fwd_nonempty u
  obtain ⟨b, hb'⟩ := g.back_nonempty v
  exact (g.edge_glb hb huv).csInf_eq ⟨_, (g.mem_edgeCosts huv).mpr ⟨a, ha, b, hb', rfl⟩⟩

theorem start_le_cost (hb : g.Bounds) (h : (u :: us).IsChain g.link) :
    g.left u + g.back u ≤ g.cost u us :=
  (g.start_glb hb u).1 ⟨us, h, rfl⟩

theorem end_le_cost (hb : g.Bounds) (h : (u :: us).IsChain g.link) :
    g.fwd (endSite u us) + g.right (endSite u us) ≤ g.cost u us :=
  (g.end_glb hb _).1 ⟨u, us, h, rfl, rfl⟩

theorem edge_le_cost (hb : g.Bounds) {x : V} {xs : List V}
    (h : (x :: xs).IsChain g.link) (hi : List.IsInfix [u, v] (x :: xs)) :
    g.fwd u + g.edge u v + g.back v ≤ g.cost x xs :=
  (g.edge_glb hb (List.isChain_cons_cons.mp (h.infix hi)).1).1 ⟨x, xs, h, hi, rfl⟩

end Graph
end Bellman
