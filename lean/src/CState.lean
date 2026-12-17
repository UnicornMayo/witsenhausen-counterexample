import CCredit

/-! Pointwise minima on a moving path. Closed incident intervals are used at
mesh nodes. The two incident rules agree there by local dominance. -/
open AppendixC.Source Finset
noncomputable section
namespace GridTransfer
variable {Ω I E : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
variable {η ν a : ℝ}

lemma semiconcave_avg {p : Law Ω} {d : ℝ} {D : Ω → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (ha : 0 ≤ a) (h : Draw p η d D) (hs : ∀ i, D i ∈ s)
    (hf : ConcaveOn ℝ s (fun z => f z - a*z^2)) :
    p.avg (fun i => f (D i)) ≤ f d + a * η^2 / 4 := by
  have he := hf.le_map_sum (t := univ) (w := p.w) (p := D)
    (fun i _ => p.nonneg i) p.total (fun i _ => hs i)
  simp only [smul_eq_mul] at he
  have hm := h.mean
  unfold Law.avg at hm
  rw [hm] at he
  have hs' := mul_le_mul_of_nonneg_left h.second ha
  unfold Law.avg at hs' ⊢
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc] at he
  rw [mul_sum] at hs'
  simp only [← mul_assoc, mul_comm a (p.w _)] at hs'
  linarith only [hs',he]

def Incident (Z : I → ℝ) (x : ℝ) (i : I) : Prop :=
  (∀ j, Z j < Z i → Z j ≤ x) ∧ (∀ j, Z i < Z j → x ≤ Z j)

def Inside (Z : I → ℝ) (x : ℝ) (i : I) : Prop :=
  (∀ j, Z j < Z i → Z j < x) ∧ (∀ j, Z i < Z j → x < Z j)

def Hit (Z : Ω → I → ℝ) (x : ℝ) (i : I) : Prop :=
  (∃ o, Z o i ≤ x) ∧ (∃ o, x ≤ Z o i)

structure Path (B : Book Ω I E η ν) (a : ℝ) where
  c : ℝ
  cap : ℝ
  gap : ℝ
  sep : ℝ
  hsep : η < sep
  hgap : η ≤ gap
  hcap : c ≤ cap
  z : I → ℝ
  Z : Ω → I → ℝ
  draw : ∀ i, Draw B.p η (z i) (fun o => Z o i)
  before : ∀ i j, z i < z j → z i + sep ≤ z j
  after : ∀ o i j, z i < z j → Z o i + sep ≤ Z o j
  distinct : Function.Injective z
  R : I → ℝ
  r : Ω × (I → Bool) → I → ℝ
  shrink : ∀ u i, r u i ≤ R i
  uncapped : Ω × (I → Bool) → E → Prop
  keep : ∀ u e, R (B.start e) + R (B.stop e) + gap < (B.edge e).d → uncapped u e
  spacing : ∀ e, (B.edge e).d = z (B.stop e) - z (B.start e)
  rounded : ∀ o e, (B.edge e).D o = Z o (B.stop e) - Z o (B.start e)
  site : I → ℝ → ℝ → ℝ → ℝ
  near : ∀ x i, |z i - x| ≤ η → site i (z i) (B.xi i) x < c
  far : ∀ x i, sep - η ≤ |z i - x| → c ≤ site i (z i) (B.xi i) x
  level : ∀ i o x, ConcaveOn ℝ (Set.uIcc (B.mark i false) (B.mark i true))
    (fun u => site i (Z o i) u x)
  cell : ∀ i x, ∃ s : Set ℝ, (∀ o, Z o i ∈ s) ∧
    ConcaveOn ℝ s (fun z' => site i z' (B.xi i) x - a*z'^2)
  state : ∀ i z' u, ConcaveOn ℝ Set.univ (fun x => site i z' u x - a*x^2)

variable {B : Book Ω I E η ν} (P : Path B a)

namespace Path
def NoHit (x : ℝ) := ∀ i, ¬ Hit P.Z x i

lemma low (x : ℝ) (i : I) (hi : Hit P.Z x i) :
    |P.z i-x| ≤ η ∧ ∀ o, |P.Z o i-x| ≤ η := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := hi
  have h (o : Ω) := (P.draw i).diam o
  refine ⟨abs_le.mpr ⟨?_,?_⟩, fun o => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hk,(abs_le.mp ((P.draw i).bounds k)).2]
  · linarith only [hj,(abs_le.mp ((P.draw i).bounds j)).1]
  · linarith only [hk,h k o]
  · linarith only [hj,h o j]

lemma order {o : Ω} {i j : I} (h : P.Z o i < P.Z o j) (hη : 0 < η) : P.z i < P.z j := by
  rcases lt_trichotomy (P.z i) (P.z j) with he|he|he
  · exact he
  · exact False.elim (h.ne (congrArg (P.Z o) (P.distinct he)))
  · linarith only [P.after o _ _ he, P.hsep,h,hη]

lemma hit_inside (hη : 0 < η) (x : ℝ) (i : I) (hi : Hit P.Z x i) (o : Ω) :
    Inside (P.Z o) x i := by
  obtain ⟨hu,hv⟩ := abs_le.mp ((P.low x i hi).2 o)
  constructor
  · intro j hj
    linarith only [hv,P.hsep,P.after o j i (P.order hj hη)]
  · intro j hj
    linarith only [hu,P.hsep,P.after o i j (P.order hj hη)]

lemma dominates (x : ℝ) (i : I) (hi : Hit P.Z x i) (j : I) :
    P.site i (P.z i) (B.xi i) x ≤ P.site j (P.z j) (B.xi j) x := by
  by_cases he : i = j
  · subst j; exact le_rfl
  obtain ⟨hl,hr⟩ := abs_le.mp (P.low x i hi).1
  refine (P.near x i (P.low x i hi).1).le.trans (P.far x j ?_)
  rcases lt_or_gt_of_ne (P.distinct.ne he) with hj|hj
  · linarith only [hl,P.before _ _ hj,le_abs_self (P.z j-x)]
  · linarith only [hr,P.before _ _ hj,neg_le_abs (P.z j-x)]

lemma sides {x : ℝ} (hx : P.NoHit x) (i : I) (o : Ω) :
    (P.z i ≤ x → P.Z o i < x) ∧ (x ≤ P.z i → x < P.Z o i) := by
  have hd := hx i
  unfold Hit at hd
  push Not at hd
  constructor
  · intro hi
    by_contra! hh
    have hl : ∀ j, x < P.Z j i := fun j => lt_of_not_ge fun h => (hd ⟨j,h⟩ o).not_ge hh
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun j => P.Z j i) (exists_point B.p)
    have hu := law_floor B.p (f := fun k => P.Z k i) (c := P.Z j i) fun k => hj k (mem_univ _)
    rw [(P.draw i).mean] at hu
    exact (hl j).not_ge (hu.trans hi)
  · intro hi
    by_contra! hh
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => P.Z j i) (exists_point B.p)
    have hu := B.p.mono (f := fun k => P.Z k i) (g := fun _ => P.Z j i) fun k => hj k (mem_univ _)
    rw [avg_const, (P.draw i).mean] at hu
    exact (hd ⟨o,hh⟩ j).not_ge (hi.trans hu)

lemma stable (hη : 0 < η) {x : ℝ} (hx : P.NoHit x) {i : I} (hi : Incident P.z x i)
    (o : Ω) : Inside (P.Z o) x i :=
  ⟨fun j hj => (P.sides hx j o).1 (hi.1 j (P.order hj hη)),
   fun j hj => (P.sides hx j o).2 (hi.2 j (P.order hj hη))⟩

def onSite (u : Ω × (I → Bool)) (i : I) (x : ℝ) :=
  P.site i (P.Z u.1 i) (B.mark i (u.2 i)) x

theorem site_avg (ha : 0 ≤ a) (x : ℝ) (i : I) :
    B.law.avg (fun u => P.onSite u i x) ≤ P.site i (P.z i) (B.xi i) x + a*η^2/4 := by
  unfold onSite Book.law
  rw [joint_marginal B.p B.prob i (fun o b => P.site i (P.Z o i) (B.mark i b) x)]
  obtain ⟨s,hs,hc⟩ := P.cell i x
  refine le_trans (b := B.p.avg (fun o => P.site i (P.Z o i) (B.xi i) x)) ?_
    (semiconcave_avg (f := fun z => P.site i z (B.xi i) x) ha (P.draw i) hs hc)
  apply Law.mono
  intro o
  have hh := (P.level i o x).2 Set.left_mem_uIcc Set.right_mem_uIcc
    (sub_nonneg.mpr (B.prob i).2) (B.prob i).1 (sub_add_cancel 1 (B.t i))
  simpa only [smul_eq_mul,Book.xi] using hh
end Path
end GridTransfer
