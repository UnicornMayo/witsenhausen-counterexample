import ESigned
import EHinge

/-! The three-dimensional switch box derived from both rays. -/
noncomputable section
namespace AppendixE
open Set AppendixD
set_option maxHeartbeats 2400000
abbrev Cuts := Fin 3 → ℝ

def Edge.actual (e : Edge) : Cuts := ![e.p,e.q,e.s]
def Edge.lo (e : Edge) : Cuts :=
  ![e.z-4.4,max (-0.96) (max (e.z+1.90) (max (e.w-4.81) (e.mid-0.60))),e.w+2.16]
def Edge.hi (e : Edge) : Cuts :=
  ![e.z-1.90,min 21.81 (min (e.z+4.81) (min (e.w-1.90) (e.mid+0.60))),e.w+4.81]
def Edge.Box (e : Edge) (c : Cuts) := ∀ i, c i ∈ Icc (e.lo i) (e.hi i)
def Physical (e : Edge) := Admissible e ∧ 1.90 ≤ e.z-e.p ∧ e.s-e.w ≤ 4.81

variable {S g : ℝ → ℝ} {m p q z : ℝ} {l r : List Edge} {e : Edge} {c : Cuts}

theorem Physical.box (h : Physical e) : e.Box e.actual := by
  obtain ⟨he,hp,hs⟩ := h
  have ht := he.link
  intro i
  fin_cases i
  · change e.p ∈ Icc (e.z-4.4) (e.z-1.90)
    exact ⟨by linarith [he.first],by linarith⟩
  · simp only [Edge.actual,Edge.lo,Edge.hi,Fin.reduceFinMk,Matrix.cons_val_one,Matrix.cons_val_zero,mem_Icc,
      max_le_iff,le_min_iff,Edge.mid,Edge.d]
    obtain ⟨hu,hv⟩ := abs_le.mp he.midpoint
    exact ⟨⟨ht.switch.1,by linarith [ht.left.1],by linarith [ht.right.2],by linarith⟩,
      ht.switch.2,by linarith [ht.left.2],by linarith [ht.right.1],by linarith⟩
  · change e.s ∈ Icc (e.w+2.16) (e.w+4.81)
    exact ⟨by linarith [he.last],by linarith⟩

theorem Recorded.nextRadius (h : Recorded S g m p q z l) : q-z ≤ 4.81 := by
  cases h with
  | stop _ he => exact he.radius.2
  | step _ he _ => exact he.link.left.2

theorem Recorded.starts (h : Recorded S g m p q z l) (hz : z < 7.30) : 1.90 ≤ q-z := by
  cases h with
  | stop _ he => exact (hz.not_ge he.mean.1).elim
  | step _ he _ => exact he.link.left.1

theorem Recorded.physical (h : Recorded S g m p q z l) (hp : 1.90 ≤ z-p) :
    ∀ a ∈ l, Physical a := by
  induction h with
  | stop _ _ => simp
  | step _ he rest ih =>
    exact List.forall_mem_cons.mpr ⟨⟨he,hp,rest.nextRadius⟩,ih he.link.right.1⟩

theorem Observed.physical (h : Observed S g m p q z l r) : ∀ a ∈ l++r, Physical a := by
  have hz := abs_le.mp h.start
  have hu := h.left.starts (by linarith)
  have hv := h.right.starts (by linarith)
  intro a ha
  exact (List.mem_append.mp ha).elim
    (h.right.physical (by linarith) a) (h.left.physical (by linarith) a)

theorem Edge.Box.middle (h : e.Box c) : -0.96 ≤ c 1 ∧ c 1 ≤ e.mid+0.60 := by
  have ht := h 1
  change max (-0.96) (max (e.z+1.90) (max (e.w-4.81) (e.mid-0.60))) ≤ c 1 ∧
    c 1 ≤ min 21.81 (min (e.z+4.81) (min (e.w-1.90) (e.mid+0.60))) at ht
  simp only [max_le_iff,le_min_iff] at ht
  exact ⟨ht.1.1,ht.2.2.2.2⟩

theorem Edge.Box.near (h : e.Box c) (hz : e.z ≤ 3.75) (hd : e.d < 6.70) :
    |c 1| ≤ 7.70 := by
  obtain ⟨hl,hr⟩ := h.middle
  unfold Edge.mid at hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Edge.Box.ordered (h : e.Box c) : c 0 < c 1 ∧ c 1 < c 2 := by
  have hp : c 0 ≤ e.z-1.90 := (h 0).2
  have hs : e.w+2.16 ≤ c 2 := (h 2).1
  have ht := h 1
  change max (-0.96) (max (e.z+1.90) (max (e.w-4.81) (e.mid-0.60))) ≤ c 1 ∧
    c 1 ≤ min 21.81 (min (e.z+4.81) (min (e.w-1.90) (e.mid+0.60))) at ht
  simp only [max_le_iff,le_min_iff] at ht
  constructor <;> linarith only [hp,hs,ht.1.2.1,ht.2.2.2.1]

#print axioms Observed.physical
end AppendixE

/-! Projections and errors for three cuts. -/
noncomputable section
namespace AppendixE
open Set Real AppendixD.Force
set_option maxHeartbeats 3000000

def Λ : Cuts := ![0.015,0.04,0.015]
theorem Λ_pos (i : Fin 3) : 0 < Λ i := by fin_cases i <;> norm_num [Λ]
def Edge.pred (e : Edge) (a g : Cuts) : Cuts :=
  fun i => End.proj (e.lo i) (e.hi i) (a i) (g i) (Λ i)

def Edge.motion (e : Edge) (h : Cuts) := ∑ i, Λ i*End.D γ (e.actual i) (h i)
def Edge.bill (e : Edge) (a g : Cuts) :=
  charge (a 0) (g 0) 0.015 + charge (a 1) (g 1) 0.04 +
    γ (e.w+2.16)*(g 2)^2/(2*0.015)

variable {e : Edge} {a b g : Cuts} {P : Cuts → ℝ}

theorem Physical.predict (he : Physical e) (a g : Cuts) : e.Box (e.pred a g) :=
  fun i => End.proj_mem ((he.box i).1.trans (he.box i).2)

theorem motion_nonneg (e : Edge) (h : Cuts) : 0 ≤ e.motion h :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Λ_pos i).le (distance_pos _ _)

theorem motion_avg (e : Edge) (a b : Cuts) :
    e.motion (fun i => (a i+b i)/2) ≤ (e.motion a + e.motion b)/2 := by
  unfold Edge.motion
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (distance_avg (e.actual i) (a i) (b i)) (Λ_pos i).le]

theorem motion_near (he : Physical e) (ha : e.Box a)
    (hz : e.z ≤ 3.75) (hd : e.d < 6.70) :
    0.04*γ 7.70*(e.q-a 1)^2/2 ≤ e.motion a := by
  have ht : ∀ y ∈ uIcc (a 1) e.q, γ 7.70 ≤ γ y := by
    have hh : e.q ∈ Icc (-7.70) 7.70 := abs_le.mp (he.box.near hz hd)
    have hm : a 1 ∈ Icc (-7.70) 7.70 := abs_le.mp (ha.near hz hd)
    intro y hy
    exact gamma_anti (abs_le.mpr ⟨(le_min hm.1 hh.1).trans hy.1,hy.2.trans (max_le hm.2 hh.2)⟩)
  apply le_trans _ (Finset.single_le_sum (f:=fun i => Λ i*End.D γ (e.actual i) (a i))
    (fun i _ => mul_nonneg (Λ_pos i).le (distance_pos _ _)) (Finset.mem_univ 1))
  change _ ≤ 0.04*End.D γ e.q (a 1)
  linarith only [distance_lower ht]

theorem initial_right {x a v : ℝ} (hv : 0 ≤ v) (ha : v ≤ a) (hx : v ≤ x) :
    End.Initial G a x (γ v) := by
  intro y hy
  have hh := (le_min ha hx).trans hy.1
  rcases _root_.le_total a y with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr (stateLaw.strict.monotone he))]
    exact G_bound he fun t ht => gamma_anti ((abs_of_nonneg hv).le.trans (ha.trans ht.1))
  rw [abs_sub_comm,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr he),
    abs_of_nonneg (sub_nonneg.mpr (stateLaw.strict.monotone he))]
  exact G_bound he fun t ht => gamma_anti ((abs_of_nonneg hv).le.trans (hh.trans ht.1))

structure Denoms (a g : Cuts) : Prop where
  first : 0 < 0.015-a 0*g 0/75
  second : 0 < 0.04-a 1*g 1/75

theorem move (he : Physical e) (ha : e.Box a) (hp : Denoms a g)
    (hc : End.Directional G γ P a e.actual g Λ) :
    P (G ∘ a) - e.bill a g + e.motion (e.pred a g) ≤ P (G ∘ e.actual) := by
  have h₁ := signed_debit (a:=a 0) (g:=g 0) (Λ_pos 0) hp.first (he.box 0)
  have h₂ := signed_debit (a:=a 1) (g:=g 1) (Λ_pos 1) hp.second (he.box 1)
  have hw : 0 ≤ e.w+2.16 := by
    have hd := he.1.within.gap.1
    unfold Edge.d at hd
    linarith only [he.1.within.mean.1,hd]
  have hi : End.Initial G (a 2) (e.pred a g 2) (γ (e.w+2.16)) :=
    initial_right hw (ha 2).1 (he.predict a g 2).1
  have h₃ := stateLaw.debit (g:=g 2) (Λ_pos 2) (ha 2) (he.box 2) rfl (gamma_pos _).le hi
  have ht := stateLaw.project hc
  unfold Edge.motion Edge.bill Edge.pred
  unfold gain at h₁ h₂
  rw [Fin.sum_univ_three] at ht ⊢
  change _ - (charge (a 0) (g 0) (Λ 0) + charge (a 1) (g 1) (Λ 1) +
    γ (e.w+2.16)*(g 2)^2/(2*Λ 2)) + _ ≤ _
  linarith only [ht,h₁,h₂,h₃]

#print axioms move
end AppendixE

/-! All three switch estimates at once. The hypotheses isolate the
curvature estimate and the analytic-to-polynomial enclosure for each
face. At zero, full switch predictions are averaged componentwise. -/
noncomputable section
namespace AppendixE
open Set Ref
set_option maxHeartbeats 2000000

structure Pair where
  objective : Face → Cuts → ℝ
  reference : Face → Cuts
  gradient : Face → Cuts

def Pair.pred (p : Pair) (e : Edge) (b : Face) := e.pred (p.reference b) (p.gradient b)
def Pair.atCuts (p : Pair) (e : Edge) (b : Face) := p.objective b (G ∘ e.actual)

def Pair.full (p : Pair) (e : Edge) :=
  if e.z < 0 then p.atCuts e .inner
  else if 0 < e.z then p.atCuts e .outer else (p.atCuts e .inner + p.atCuts e .outer)/2

def Pair.prediction (p : Pair) (e : Edge) : Cuts :=
  if e.z < 0 then p.pred e .inner
  else if 0 < e.z then
    if 7.30 ≤ e.w ∧ 0 < e.changeMass then p.pred e .terminal else p.pred e .outer
  else fun i => (p.pred e .inner i+p.pred e .outer i)/2

structure Pair.Check (p : Pair) (e : Edge) (b : Face) : Prop where
  box : e.Box (p.reference b)
  denoms : Denoms (p.reference b) (p.gradient b)
  curvature : End.Directional G γ (p.objective b) (p.reference b) e.actual (p.gradient b) Λ
  referenceBound : e.base + mu e.z*e.density*(e.d-delta e.z)^2 <
    p.objective b (G ∘ p.reference b) - e.bill (p.reference b) (p.gradient b)

structure Pair.Tested (p : Pair) (e : Edge) : Prop where
  face : ∀ b : Face, b.Valid e → p.Check e b
  rate : p.atCuts e .terminal = p.atCuts e .outer-0.014*e.changeMass

variable {e : Edge} {p : Pair} {b : Face}

theorem Pair.inside (he : Physical e) (p : Pair) : e.Box (p.prediction e) := by
  unfold Pair.prediction
  split
  · exact he.predict _ _
  split
  · split <;> exact he.predict _ _
  intro i
  have hu : p.pred e .inner i ∈ Icc (e.lo i) (e.hi i) := he.predict _ _ i
  have hv : p.pred e .outer i ∈ Icc (e.lo i) (e.hi i) := he.predict _ _ i
  exact ⟨by linarith [hu.1,hv.1],by linarith [hu.2,hv.2]⟩

theorem Pair.Check.actual (ht : p.Check e b) (he : Physical e) :
    e.base + mu e.z*e.density*(e.d-delta e.z)^2 + e.motion (p.pred e b) < p.atCuts e b := by
  have hh := ht.referenceBound
  exact (add_lt_add_left hh _).trans_le (move he ht.box ht.denoms ht.curvature)

theorem Pair.Tested.surplus (ht : p.Tested e) (he : Physical e) :
    e.base + e.penalty + e.motion (p.prediction e) + e.hinge < p.full e := by
  have hn := he.1.within.mean.1
  have hu := he.1.within.mean.2
  unfold Pair.prediction Pair.full
  rcases lt_trichotomy e.z 0 with hz|hz|hz
  · rw [ite_eq_left hz,ite_eq_left hz]
    linarith only [(ht.face .inner ⟨hn,hz.le⟩).actual he,he.1.reserve hz.le]
  · rw [ite_eq_right hz.not_lt,ite_eq_right hz.not_lt,ite_eq_right hz.not_gt,ite_eq_right hz.not_gt]
    linarith only [(ht.face .inner ⟨hn,hz.le⟩).actual he,(ht.face .outer ⟨hz.ge,hu⟩).actual he,
      he.1.reserve hz.le,motion_avg e (p.pred e .inner) (p.pred e .outer)]
  rw [ite_eq_right hz.not_gt,ite_eq_right hz.not_gt,ite_eq_left hz,ite_eq_left hz]
  have hv : e.penalty = mu e.z*e.density*(e.d-delta e.z)^2 := by
    unfold Edge.penalty pen coeff
    rw [ite_eq_left hz]
    rfl
  rw [hv]
  split
  next hc =>
    rw [Edge.hinge,ite_eq_left hc.1,max_eq_left hc.2.le]
    linarith only [(ht.face .terminal ⟨hz.le,hu⟩).actual he,ht.rate]
  next hc =>
    have hn : e.hinge = 0 := by
      unfold Edge.hinge
      split
      next hw => rw [max_eq_right (le_of_not_gt fun hh => hc ⟨hw,hh⟩),mul_zero]
      rfl
    rw [hn,add_zero]
    exact (ht.face .outer ⟨hz.le,hu⟩).actual he

#print axioms Pair.Tested.surplus
end AppendixE
