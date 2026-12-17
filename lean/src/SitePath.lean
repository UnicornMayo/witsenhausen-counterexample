import CNode
import XJoint

/-! Use the general prices proved in XSite and XJoint. The data at an
original site follow that site's type if its position is rounded. -/
noncomputable section
namespace GridTransfer.SiteLink
open WitsExt Set
open scoped Classical
set_option maxHeartbeats 1700000
variable {Ω I E : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] {η ν a : ℝ}

structure Layout (B : Book Ω I E η ν) where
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

variable {B : Book Ω I E η ν}
def levels (B : Book Ω I E η ν) (i : I) := uIcc (B.mark i false) (B.mark i true)

lemma level_mem (B : Book Ω I E η ν) (i : I) (b : Bool) : B.mark i b ∈ levels B i := by
  cases b
  · exact left_mem_uIcc
  exact right_mem_uIcc

lemma xi_mem (B : Book Ω I E η ν) (i : I) : B.xi i ∈ levels B i :=
  (convex_uIcc (𝕜:=ℝ) _ _) (level_mem B i false) (level_mem B i true)
    (sub_nonneg.mpr (B.prob i).2) (B.prob i).1 (sub_add_cancel _ _)

/-- The path record is total in the mark. Outside the allowable interval
use an endpoint. This extension is never sampled. -/
def useLevel (B : Book Ω I E η ν) (i : I) (u : ℝ) :=
  if u ∈ levels B i then u else B.mark i false

lemma use_mem (B : Book Ω I E η ν) (i : I) (u : ℝ) : useLevel B i u ∈ levels B i := by
  unfold useLevel
  split
  · assumption
  exact level_mem B i false

lemma use_eq {i : I} {u : ℝ} (hu : u ∈ levels B i) : useLevel B i u = u := by rw [useLevel,ite_eq_left hu]

structure Prices (A : Layout B) (d : ℝ → Site.Data) (a : ℝ) : Prop where
  coeff : ∀ i, (d (A.z i)).a = a
  near : ∀ i, (d (A.z i)).L+a*η^2 < A.c
  finite : ∀ i u, u ∈ levels B i → (d (A.z i)).FiniteAt u
  concave : ∀ i t, t ∈ Icc 0 (d (A.z i)).T →
    ConcaveOn ℝ (levels B i) ((d (A.z i)).W t)
  affine : ∀ i, ∃ S : Set ℝ, (∀ o, A.Z o i ∈ S) ∧ Convex ℝ S ∧
    ∀ z ∈ S, ∀ w ∈ S, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
      (d (A.z i)).τ (u*z+v*w)=u*(d (A.z i)).τ z+v*(d (A.z i)).τ w
  far : ∀ i x, A.sep-η ≤ |A.z i-x| →
    A.c ≤ (d (A.z i)).price (A.z i) (B.xi i) x
  farGrid : ∀ o i b x, A.sep-η ≤ |A.Z o i-x| →
    A.c ≤ (d (A.z i)).price (A.Z o i) (B.mark i b) x

namespace Prices
variable {A : Layout B} {d : ℝ → Site.Data} (p : Prices A d a)
include p in
lemma joint (i : I) : (d (A.z i)).Joint (levels B i) (d (A.z i)).price :=
  Site.Data.price_joint (convex_uIcc _ _) (p.finite i) (p.concave i)

include p in
lemma cap (i : I) (z u x : ℝ) :
    (d (A.z i)).price z u x ≤ a*(x-z)^2+(d (A.z i)).L := by
  rw [Site.Data.price,p.coeff]
  exact add_le_add_right (min_le_left _ _) _

def path : Path B a where
  c := A.c
  cap := A.cap
  gap := A.gap
  sep := A.sep
  hsep := A.hsep
  hgap := A.hgap
  hcap := A.hcap
  z := A.z
  Z := A.Z
  draw := A.draw
  before := A.before
  after := A.after
  distinct := A.distinct
  R := A.R
  r := A.r
  shrink := A.shrink
  uncapped := A.uncapped
  keep := A.keep
  spacing := A.spacing
  rounded := A.rounded
  site i z u x := (d (A.z i)).price z (useLevel B i u) x
  near x i hx := near_cap ((p.coeff i) ▸ (d (A.z i)).positive.le) (p.near i) hx (p.cap i _ _ _)
  far x i hx := by rw [use_eq (xi_mem B i)]; exact p.far i x hx
  level i o x := ((p.joint i).mark (convex_uIcc _ _) _ x).congr (fun u hu => by rw [use_eq hu])
  cell i x := by
    obtain ⟨S,hS,hc,ha⟩ := p.affine i
    have h := (p.joint i).site (xi_mem B i) x hc ha
    rw [p.coeff] at h
    exact ⟨S,hS,by simpa only [use_eq (xi_mem B i)] using h⟩
  state i z u := by
    have h := (p.joint i).state (use_mem B i u) z
    rwa [p.coeff] at h

lemma original (i : I) (x : ℝ) :
    p.path.site i (A.z i) (B.xi i) x = (d (A.z i)).price (A.z i) (B.xi i) x := by
  change (d (A.z i)).price (A.z i) (useLevel B i _) x = _
  rw [use_eq (xi_mem B i)]

lemma rounded (o : Ω × (I → Bool)) (i : I) (x : ℝ) :
    p.path.onSite o i x = (d (A.z i)).price (A.Z o.1 i) (B.mark i (o.2 i)) x := by
  change (d (A.z i)).price (A.Z o.1 i) (useLevel B i _) x = _
  rw [use_eq (level_mem B i (o.2 i))]

theorem mesh : p.path.RoundedSites := by
  constructor
  · intro o i
    rw [p.rounded]
    refine (p.cap _ _ _ _).trans ?_
    change _ ≤ A.c
    change a*(A.Z o.1 i-A.Z o.1 i)^2 + _ ≤ _
    have ha : 0 < a := (p.coeff i) ▸ (d (A.z i)).positive
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    linarith only [p.near i,mul_nonneg ha.le (sq_nonneg η)]
  · intro o i x hx
    rw [p.rounded]
    exact p.farGrid o.1 i (o.2 i) x hx
end Prices
end GridTransfer.SiteLink
