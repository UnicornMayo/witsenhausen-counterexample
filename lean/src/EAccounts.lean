import ESwitches

/-! Fourth-order deduction using the actual two conditional group laws.
The only predictor inputs here are the two second moments and the
bounds on the reference slope and centering. -/
noncomputable section
namespace AppendixE
open Real Set MeasureTheory AppendixD.Bayes
set_option maxHeartbeats 1900000

structure Predictor where
  k : ℝ → ℝ
  b : ℝ → ℝ
def Predictor.v (u : Predictor) (z x : ℝ) := u.k z*(x-u.b z)
def Predictor.moment (u : Predictor) (z p q : ℝ) (j : ℕ) :=
  ∫ x, (u.v z x)^j ∂group p q

structure Predictor.Bounded (u : Predictor) (z p q : ℝ) : Prop where
  slope : |u.k z| ≤ 0.036
  offset : z-u.b z ∈ Icc (min (0.14*z) 0) (max (0.14*z) 0)
  second : u.moment z p q 2 ≤ 0.010

def Predictor.error (u : Predictor) (e : Edge) :=
  if e.d ≤ 6.4 then 0.0135*((G e.q-G e.p)+(G e.s-G e.q))*
    (u.moment e.z e.p e.q 4+u.moment e.w e.q e.s 4) else 0

variable {z x p q C : ℝ} {e : Edge} {u : Predictor}

theorem Predictor.Bounded.sup (h : u.Bounded z p q)
    (hl : -(C:ℝ) ≤ 0.036*(x-z+min (0.14*z) 0))
    (hr : 0.036*(x-z+max (0.14*z) 0) ≤ C) : |u.v z x| ≤ C := by
  rw [Predictor.v,abs_mul]
  apply (mul_le_mul_of_nonneg_right h.slope (abs_nonneg _)).trans
  rcases _root_.le_total (x-u.b z) 0 with hn|hn
  · rw [abs_of_nonpos hn]
    linarith only [hl,h.offset.1]
  rw [abs_of_nonneg hn]
  linarith only [hr,h.offset.2]

theorem Predictor.Bounded.fourth (h : u.Bounded z p q) (hp : p < q)
    (hb : ∀ x ∈ Ioo p q, |u.v z x| ≤ C) : u.moment z p q 4 ≤ C^2*0.010 := by
  let _ := group_prob hp
  have hi (i : ℕ) : Integrable (fun x => (u.v z x)^i) (group p q) :=
    (group_id _ _).int (f:=fun x => (u.v z x)^i) (by unfold Predictor.v; fun_prop)
  apply le_trans _ (mul_le_mul_of_nonneg_left h.second (sq_nonneg C))
  rw [Predictor.moment,Predictor.moment,← integral_const_mul]
  apply integral_mono_ae (hi 4) ((hi 2).const_mul _)
  filter_upwards [group_interior p q] with x hx
  have ht := pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2
  rw [sq_abs] at ht
  simpa only [← pow_add,show 2+2=(4:ℕ) by decide] using
    mul_le_mul_of_nonneg_right ht (sq_nonneg (u.v z x))

theorem Physical.mass (he : Physical e) :
    0 ≤ (G e.q-G e.p)+(G e.s-G e.q) ∧
    (G e.q-G e.p)+(G e.s-G e.q) ≤ Short.surv (e.z-4.4) := by
  obtain ⟨h₁,h₂⟩ : e.p < e.q ∧ e.q < e.s := he.box.ordered
  rw [show (G e.q-G e.p)+(G e.s-G e.q) = G e.s-G e.p by ring]
  refine ⟨sub_nonneg.mpr (stateLaw.strict.monotone (h₁.trans h₂).le),?_⟩
  unfold G Short.surv
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr (h₁.trans h₂).le) measurableSet_Iic]
  apply measureReal_mono
  intro x hx
  have hp : e.p < x := not_le.mp hx.2
  show e.z-4.4 ≤ x
  linarith only [he.1.first,hp]
  exact measure_ne_top _ _

theorem Physical.quartic (he : Physical e)
    (hb : e.d ≤ 6.4 → u.Bounded e.z e.p e.q ∧ u.Bounded e.w e.q e.s) :
    u.error e ≤ e.debit := by
  unfold Predictor.error Edge.debit
  split
  case isFalse => exact le_rfl
  rename_i hd
  obtain ⟨h₁,h₂⟩ := hb hd
  obtain ⟨hp,hq⟩ : e.p < e.q ∧ e.q < e.s := he.box.ordered
  have hz := he.1.within.short hd
  have hn := he.1.within.mean.1
  have ht := he.1.within.gap.1
  have hv := (abs_le.mp he.1.midpoint).2
  unfold Edge.d at hd ht
  apply Short.error_bound _ _ he.mass.1 he.mass.2
  · apply h₁.fourth hp
    intro x hx
    apply h₁.sup
    · rcases _root_.le_total (0.14*e.z) 0 with ha|ha
      · rw [min_eq_left ha]; linarith only [he.1.first,hn,hx.1]
      rw [min_eq_right ha]; linarith only [he.1.first,hx.1]
    rcases _root_.le_total (0.14*e.z) 0 with ha|ha
    · rw [max_eq_right ha]; linarith only [hv,hd,hx.2]
    rw [max_eq_left ha]; linarith only [hv,hd,hx.2,hz]
  apply h₂.fourth hq
  intro x hx
  have hw : 0 ≤ 0.14*e.w := by linarith only [hn,ht]
  apply h₂.sup
  · rw [min_eq_right hw]; linarith only [he.1.link.right.2,hx.1]
  rw [max_eq_left hw]; linarith only [he.2.2,hz,hd,hx.2]

#print axioms Physical.quartic
end AppendixE

/-! Common prediction at an actual group, with one or two neighbors.
This calculation takes place before integration and gives the exact
nonnegative cross term discarded by the stability theorem. -/
noncomputable section
namespace AppendixE
open MeasureTheory Set AppendixD
set_option maxHeartbeats 1400000

structure Side where
  active : Bool
  alphaDiff : ℝ
  beta : ℝ
  eta : ℝ

def Side.ell (a : Side) : ℝ := if a.active then 0.40 else 0.25
def Side.T (a : Side) (u v : ℝ) :=
  2*(a.alphaDiff-2*a.eta*u)*v+3*a.beta*(v^2-u)

structure Local where
  z : ℝ
  k : ℝ
  b : ℝ
  u : ℝ
  left : Side
  right : Side

def Local.v (a : Local) (x : ℝ) := a.k*(x-a.b)
def Local.predict (a : Local) (x : ℝ) := a.z + a.v x -
  (a.left.T a.u (a.v x) + a.right.T a.u (a.v x))/(2*a.left.ell+2*a.right.ell)
def Side.paid (s : Side) (a : Local) (x y : ℝ) :=
  s.ell * (y-a.z-a.v x+s.T a.u (a.v x)/(2*s.ell))^2
def Local.paid (a : Local) (x y : ℝ) :=
  a.left.paid a x y+a.right.paid a x y
def Local.active (a : Local) := a.left.active = true ∨ a.right.active = true

theorem Side.pos (s : Side) : 0 < s.ell := by unfold ell; split <;> norm_num

theorem balance (p q a b δ : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p*(δ+a/(2*p))^2+q*(δ+b/(2*q))^2 =
      (p+q)*(δ+(a+b)/(2*p+2*q))^2 + (q*a-p*b)^2/(4*p*q*(p+q)) := by
  have ht : 0 < 2*p+2*q := by positivity
  field_simp
  ring

theorem Local.common {a : Local} (ha : a.active) (x y : ℝ) :
    0.65*(y-a.predict x)^2 ≤ a.paid x y := by
  have ht : 0.65 ≤ a.left.ell+a.right.ell := by
    unfold Side.ell
    rcases ha with h|h <;> simp only [h,↓reduceIte] <;> split <;> norm_num
  have hp := a.left.pos
  have hq := a.right.pos
  unfold Local.paid Side.paid
  rw [balance _ _ _ _ _ hp hq]
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rw [Local.predict,show ∀ t : ℝ, y-(a.z+a.v x-t) = y-a.z-a.v x+t by intro t;ring]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

def predictionError (S : ℝ → ℝ) (a : ℝ → Local) (I : Set ℝ) :=
  ∫ x in I, (S x-(a x).predict x)^2 ∂Bayes.source
def controlSavings (S : ℝ → ℝ) (a : ℝ → Local) (I : Set ℝ) :=
  ∫ x in I, (a x).paid x (S x) ∂Bayes.source

theorem prediction_nonneg (S : ℝ → ℝ) (a : ℝ → Local) (I : Set ℝ) :
    0 ≤ predictionError S a I := integral_nonneg (fun _ => sq_nonneg _)

theorem common_prediction {S : ℝ → ℝ} {a : ℝ → Local} {I : Set ℝ}
    (h : ∀ᵐ x ∂Bayes.source.restrict I, (a x).active)
    (hi : IntegrableOn (fun x => (a x).paid x (S x)) I Bayes.source)
    :
    0.65*predictionError S a I ≤ controlSavings S a I := by
  unfold predictionError controlSavings
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (by norm_num) (sq_nonneg _))
    hi (h.mono fun x hx => Local.common hx x (S x))

#print axioms common_prediction
end AppendixE

/-! From the two terminal comparisons and the integrated local cost
bound to the full joint surplus, using each actual pair once. -/
noncomputable section
namespace AppendixE
open Real Set MeasureTheory AppendixD
set_option maxHeartbeats 2100000

def endpoint : List Edge → ℝ → ℝ
  | [], q => q
  | e::l, _ => endpoint l e.s

def retained (p q : ℝ) (l r : List Edge) := Icc (-endpoint r (-p)) (endpoint l q)

def lastCharge : List Edge → ℝ
  | [] => 0
  | [e] => e.hinge
  | _::f::t => lastCharge (f::t)

theorem last_le (l : List Edge) : lastCharge l ≤ total Edge.hinge l := by
  induction l with
  | nil => simp [lastCharge]
  | cons e l ih =>
    cases l with
    | nil => simp [lastCharge]
    | cons a t =>
      rw [lastCharge,total_cons]
      exact ih.trans (le_add_of_nonneg_left e.hinge_nonneg)

structure Accounting where
  pair : Edge → Pair
  predictor : Predictor
  localData : ℝ → Local
  terminalR : ℝ
  terminalL : ℝ

def Accounting.raw (a : Accounting) (e : Edge) := (a.pair e).full e - a.predictor.error e
def Accounting.motion (a : Accounting) (e : Edge) := e.motion ((a.pair e).prediction e)

structure Accounting.Input (a : Accounting) (S : ℝ → ℝ) (p q : ℝ) (l r : List Edge) (J : ℝ) : Prop where
  active : ∀ᵐ x ∂Bayes.source.restrict (retained p q l r), (a.localData x).active
  integrable : IntegrableOn (fun x => (a.localData x).paid x (S x)) (retained p q l r) Bayes.source
  localCost : 0.16691 + controlSavings S a.localData (retained p q l r) +
    total a.raw (l++r) + a.terminalR + a.terminalL ≤ J
  right : -(1.46/1000000)-lastCharge l ≤ a.terminalR
  left : -(1.46/1000000)-lastCharge r ≤ a.terminalL
  tests : ∀ e ∈ l++r, (a.pair e).Tested e
  moments : ∀ e ∈ l++r, e.d ≤ 6.4 →
    a.predictor.Bounded e.z e.p e.q ∧ a.predictor.Bounded e.w e.q e.s

variable {a : Accounting} {S g : ℝ → ℝ} {p q m z J : ℝ} {l r : List Edge}

theorem Accounting.motion_pos (a : Accounting) (e : Edge) : 0 ≤ a.motion e := motion_nonneg _ _

theorem Accounting.Input.total_bound (h : a.Input S p q l r J) (hr : Observed S g m p q z l r) :
    total (Edge.cost a.motion) (l++r) + lastCharge l + lastCharge r ≤ total a.raw (l++r) := by
  have h₁ : total (Edge.cost a.motion) (l++r) + total Edge.hinge (l++r) ≤ total a.raw (l++r) := by
    have ht : ∀ e ∈ l++r, Edge.cost a.motion e + e.hinge ≤ a.raw e := by
      intro e he
      have hv := hr.physical e he
      have hh := (h.tests e he).surplus hv
      unfold Edge.cost Edge.net Accounting.motion Accounting.raw
      linarith only [hh,hv.quartic (h.moments e he)]
    have he := total_mono (f:=fun e => Edge.cost a.motion e+e.hinge) (g:=a.raw) ht
    have ha (t : List Edge) : total (fun e => Edge.cost a.motion e+e.hinge) t =
        total (Edge.cost a.motion) t + total Edge.hinge t := by
      induction t with
      | nil => simp
      | cons e t ih => rw [total_cons,total_cons,total_cons,ih];ring
    rwa [ha] at he
  rw [total_append Edge.hinge] at h₁
  linarith only [h₁,last_le l,last_le r]

theorem Accounting.Input.compared (h : a.Input S p q l r J) (hr : Observed S g m p q z l r) :
    Compared J (predictionError S a.localData (retained p q l r)) a.motion (l++r) := by
  unfold Compared
  linarith only [h.total_bound hr,h.left,h.right,h.localCost,common_prediction h.active h.integrable]

def IncidentSwitch (a : Accounting) (l : List Edge) :=
  ∃ e t, l = e::t ∧ |e.q-(a.pair e).prediction e 1| < 0.165

theorem Accounting.Input.final (h : a.Input S p q l r J) (hr : Observed S g m p q z l r)
    (hu : J ≤ 0.16692231009566) :
    Incident z l ∧ Incident (-z) r ∧ IncidentSwitch a l ∧ IncidentSwitch a r ∧
    Stable J (predictionError S a.localData (retained p q l r)) a.motion (l++r) := by
  have hs := hr.start
  have hm : ∀ e ∈ l++r, 0 ≤ a.motion e := fun e _ => a.motion_pos e
  have ha := prediction_nonneg S a.localData (retained p q l r)
  obtain ⟨h₁,h₂,ht⟩ := stability hr.right.sequence hr.left.sequence hs hu ha hm (h.compared hr)
  refine ⟨h₁,h₂,?_,?_,ht⟩
  · obtain ⟨e,t,he,hz,hd,_⟩ := h₁
    have hv : e ∈ l++r := List.mem_append.mpr (.inl (by simp [he]))
    have hp := hr.physical e hv
    exact ⟨e,t,he,ht.switch hu ha hm hv (motion_near hp (Pair.inside hp _)
      (hz.le.trans (abs_le.mp hs).2) hd)⟩
  obtain ⟨e,t,he,hz,hd,_⟩ := h₂
  have hv : e ∈ l++r := List.mem_append.mpr (.inr (by simp [he]))
  have hp := hr.physical e hv
  exact ⟨e,t,he,ht.switch hu ha hm hv (motion_near hp (Pair.inside hp _)
    (by linarith [hz,(abs_le.mp hs).1]) hd)⟩

#print axioms Accounting.Input.final
end AppendixE
