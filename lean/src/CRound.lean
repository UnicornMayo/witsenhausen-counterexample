import CState

open AppendixC.Source Finset
noncomputable section
namespace GridTransfer
variable {Ω I E : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
variable {η ν a : ℝ} {B : Book Ω I E η ν}

lemma Draw.translate {p : Law Ω} {z : ℝ} {Z : Ω → ℝ} (h : Draw p η z Z) (r : ℝ) :
    Draw p η (z+r) (fun i => Z i+r) := by
  constructor
  · simp only [Law.avg,mul_add,sum_add_distrib,← sum_mul,p.total,one_mul]
    exact congrArg (· + r) h.mean
  · intro i j; linarith only [h.diam i j]

lemma Draw.mix {p : Law Ω} {l r t : ℝ} {L R : Ω → ℝ} (hl : Draw p η l L) (hr : Draw p η r R)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    Draw p η ((1-t)*l+t*r) (fun i => (1-t)*L i+t*R i) := by
  constructor
  · rw [← hl.mean, ← hr.mean, ← avg_scale, ← avg_scale]
    simp only [Law.avg,mul_add,sum_add_distrib]
  · intro i j
    linarith only [mul_le_mul_of_nonneg_left (hl.diam i j) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (hr.diam i j) ht.1]

lemma sq_avg {p : Law Ω} {z : ℝ} {Z : Ω → ℝ} (h : Draw p η z Z) (ha : 0 ≤ a)
    (x c : ℝ) : p.avg (fun i => c+a*(Z i-x)^2) ≤ c+a*(z-x)^2+a*η^2/4 := by
  have he := (h.translate (-x)).second
  simp only [← sub_eq_add_neg] at he
  rw [p.affine c a (fun i => (Z i-x)^2)]
  linarith only [mul_le_mul_of_nonneg_left he ha]

namespace Path
variable (P : Path B a)

/-- A minimizing term in the simplified rule, including either ray and the
empty list. A point of a distance interval is a competitor. -/
inductive Active (x H : ℝ) : Prop
  | cap (h : P.cap ≤ H)
  | empty (hI : IsEmpty I) (h : P.c ≤ H)
  | site (i : I) (incident : Incident P.z x i) (h : P.site i (P.z i) (B.xi i) x ≤ H)
  | ray (i : I) (y : ℝ) (sign : ℝ)
      (side : sign = 1 ∨ sign = -1)
      (endpt : ∀ j, 0 ≤ sign * (P.z i - P.z j))
      (bound : 0 ≤ sign * (x - P.z i))
      (feasible : P.R i ≤ sign * (y - P.z i))
      (h : P.c+a*(y-x)^2 ≤ H)
  | gap (e : E) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1)
      (left : P.z (B.start e) ≤ x) (right : x ≤ P.z (B.stop e))
      (openGap : P.R (B.start e) + P.R (B.stop e) + P.gap < (B.edge e).d)
      (h : P.c + a*((1-t)*(P.z (B.start e)+P.R (B.start e)) +
        t*(P.z (B.stop e) + -P.R (B.stop e))-x)^2 ≤ H)

structure Tests (u : Ω × (I → Bool)) (x f : ℝ) (atSite : I → Prop) : Prop where
  cap : f ≤ P.cap
  empty : IsEmpty I → f ≤ P.c
  site : ∀ i, atSite i → f ≤ P.onSite u i x
  ray : ∀ i y sign, (sign = 1 ∨ sign = -1) →
    (∀ j, 0 ≤ sign * (P.z i - P.z j)) → 0 ≤ sign * (x-P.Z u.1 i) →
    P.r u i ≤ sign * (y-P.Z u.1 i) → f ≤ P.c + a*(y-x)^2
  gap : ∀ e y, P.Z u.1 (B.start e) ≤ x → x ≤ P.Z u.1 (B.stop e) →
    P.uncapped u e → P.Z u.1 (B.start e) + P.r u (B.start e) ≤ y →
    y ≤ P.Z u.1 (B.stop e) - P.r u (B.stop e) → f ≤ P.c + a*(y-x)^2

lemma Active.hit {x H : ℝ} (h : P.Active x H) (ha : 0 ≤ a) (i : I) (hi : Hit P.Z x i) :
    P.site i (P.z i) (B.xi i) x ≤ H := by
  have hn := (P.near x i (P.low x i hi).1).le
  cases h with
  | cap b => exact hn.trans (P.hcap.trans b)
  | empty _ b => exact hn.trans b
  | site j _ b => exact (P.dominates x i hi j).trans b
  | ray _ _ _ _ _ _ _ b | gap _ _ _ _ _ _ b =>
    exact hn.trans ((le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))).trans b)

lemma feasible (u : Ω × (I → Bool)) (e : E) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1)
    (hop : P.R (B.start e) + P.R (B.stop e) + P.gap < (B.edge e).d) :
    let y := (1-t)*(P.Z u.1 (B.start e)+P.R (B.start e)) +
      t*(P.Z u.1 (B.stop e) + -P.R (B.stop e))
    P.Z u.1 (B.start e)+P.r u (B.start e) ≤ y ∧ y ≤ P.Z u.1 (B.stop e)-P.r u (B.stop e) := by
  have hb := (abs_le.mp ((B.edge e).hD.bounds u.1)).1
  rw [P.rounded] at hb
  have hl : P.Z u.1 (B.start e)+P.R (B.start e) ≤ P.Z u.1 (B.stop e)-P.R (B.stop e) := by
    linarith only [hop,hb,P.hgap]
  constructor
  · linarith only [P.shrink u (B.start e),mul_le_mul_of_nonneg_left hl ht.1]
  · linarith only [P.shrink u (B.stop e),mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2)]

/-- Only the active term pays a rounding error, irrespective of path length. -/
theorem round_min (hη : 0 < η) (ha : 0 ≤ a) {x H : ℝ} (h : P.Active x H)
    (f : Ω × (I → Bool) → ℝ)
    (hf : ∀ u, P.Tests u x (f u) (Inside (P.Z u.1) x)) :
    B.law.avg f ≤ H + a*η^2/4 := by
  have hs (i : I) (hi : ∀ o, Inside (P.Z o) x i) (hb : P.site i (P.z i) (B.xi i) x ≤ H) :
      B.law.avg f ≤ H+a*η^2/4 :=
    (B.law.mono (g := fun u => P.onSite u i x) fun u => (hf u).site i (hi _)).trans
      ((P.site_avg ha x i).trans (add_le_add_left hb _))
  by_cases hx : P.NoHit x
  · have hsq {y : ℝ} {Y : Ω → ℝ} (hy : Draw B.p η y Y)
        (hb : P.c+a*(y-x)^2 ≤ H) (hr : ∀ u, f u ≤ P.c+a*(Y u.1-x)^2) :
        B.law.avg f ≤ H+a*η^2/4 := by
      refine (B.law.mono hr).trans ?_
      rw [Book.law, Law.fst B.p _ (fun o => P.c + a*(Y o-x)^2)]
      exact (sq_avg hy ha x P.c).trans (add_le_add_left hb _)
    cases h with
    | cap b | empty _ b =>
      apply le_trans (b := B.law.avg (fun _ => H))
      · first | exact B.law.mono fun u => (hf u).cap.trans b
              | exact B.law.mono fun u => ((hf u).empty ‹IsEmpty I›).trans b
      · rw [avg_const]; exact le_add_of_nonneg_right (by positivity)
    | site i hi b => exact hs i (P.stable hη hx hi) b
    | ray i y sign side endpt bound hy b =>
      apply hsq (y := P.z i + (y-P.z i)) ((P.draw i).translate (y-P.z i)) (by simpa using b)
      intro u
      apply (hf u).ray i _ sign side endpt
      · rcases side with rfl | rfl
        · linarith only [(P.sides hx i u.1).1 (by linarith only [bound])]
        · linarith only [(P.sides hx i u.1).2 (by linarith only [bound])]
      · linarith only [hy,P.shrink u i]
    | gap e t ht hl hr hop b =>
      apply hsq (((P.draw (B.start e)).translate (P.R (B.start e))).mix
        ((P.draw (B.stop e)).translate (-P.R (B.stop e))) ht) b
      intro u
      exact (hf u).gap e _ ((P.sides hx _ _).1 hl).le ((P.sides hx _ _).2 hr).le
        (P.keep u e hop) (P.feasible u e t ht hop).1 (P.feasible u e t ht hop).2
  · unfold NoHit at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact hs i (P.hit_inside hη x i hi) (Active.hit P h ha i hi)
end Path
end GridTransfer
