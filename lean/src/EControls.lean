import EPrice

/-! Direct construction of the piecewise quadratic sender predictor,
in a single orientation from the leftmost group to the rightmost. -/
noncomputable section
namespace AppendixE.Price
open AppendixD MeasureTheory Set End.Ref
set_option maxHeartbeats 1800000

def neg (s : Side) : Side := ⟨s.active,s.alphaDiff,-s.beta,s.eta⟩
def forward (e : Edge) : Side := side e.z e.d (logMass (G ∘ e.actual))
def backward (e : Edge) : Side := neg (side (-e.w) e.d (-(logMass (G ∘ e.actual))))
def localGroup (z : ℝ) (a b' : Side) : Local := ⟨z,k z,b z,u z,a,b'⟩

def scan (x : ℝ) : List Edge → ℝ → Side → Local
  | [], z, prev => localGroup z prev (vacant z)
  | e::t, _, prev => if x ≤ e.q then localGroup e.z prev (forward e)
                     else scan x t e.w (backward e)

def flip (a : Local) : Local := ⟨-a.z,a.k,-a.b,a.u,neg a.right,neg a.left⟩

theorem flip_paid (a : Local) (x y : ℝ) :
    (flip a).paid x y = a.paid (-x) (-y) := by
  have hv : (flip a).v x = -a.v (-x) := by unfold flip Local.v;dsimp;ring
  have hs (s : Side) (v : ℝ) : (neg s).T a.u (-v) = -s.T a.u v := by
    simp only [neg,Side.T]
    ring
  have he (s : Side) : (neg s).paid (flip a) x y = s.paid a (-x) (-y) := by
    unfold Side.paid
    rw [hv]
    change s.ell*(y- -a.z- -a.v (-x)+(neg s).T a.u (-a.v (-x))/(2*s.ell))^2 = _
    rw [hs]
    congr 1
    rw [show y- -a.z- -a.v (-x)+ -s.T a.u (a.v (-x))/(2*s.ell) =
      -(-y-a.z-a.v (-x)+s.T a.u (a.v (-x))/(2*s.ell)) by ring,neg_sq]
  exact (congrArg₂ (· + ·) (he a.right) (he a.left)).trans (add_comm _ _)

theorem flip_active {a : Local} (ha : a.active) : (flip a).active := ha.symm

/-- The first group is used once. The preceding groups use the outward
coordinates of the left ray, reflected back to the initial state. -/
def locals (l r : List Edge) (x : ℝ) : Local :=
  match l,r with
  | e::t, a::u => if x < e.p then flip (scan (-x) u a.w (backward a))
      else scan x (e::t) e.z (neg (forward a))
  | _,_ => localGroup 0 (vacant 0) (vacant 0)

theorem active_scan (x : ℝ) (l : List Edge) (z : ℝ) (a : Side)
    (h : l ≠ [] ∨ a.active = true) : (scan x l z a).active := by
  induction l generalizing z a with
  | nil => exact Or.inl (h.resolve_left (not_not.mpr rfl))
  | cons e t ih =>
    rw [scan]
    split
    · exact Or.inr rfl
    exact ih _ _ (.inr rfl)

variable {S g : ℝ → ℝ} {m p q z : ℝ} {l r : List Edge}

theorem locals_active (h : Observed S g m p q z l r) (x : ℝ) : (locals l r x).active := by
  obtain ⟨e,t,hl,_,_,_⟩ := h.right.sequence.cons (by linarith [(abs_le.mp h.start).2])
  obtain ⟨a,u,hr,_,_,_⟩ := h.left.sequence.cons (by linarith [(abs_le.mp h.start).1])
  rw [hl,hr,locals]
  split
  · exact flip_active (active_scan _ _ _ _ (.inr rfl))
  exact active_scan _ _ _ _ (.inr rfl)

theorem integrable_local (a : Local) (hs : Monotone S) (p q : ℝ) :
    IntegrableOn (fun x => a.paid x (S x)) (Icc p q) Bayes.source := by
  let f (y : ℝ × ℝ) := a.paid y.1 y.2
  have hc : Continuous f := by unfold f Local.paid Side.paid Side.T Local.v; fun_prop
  have hm := hc.measurable.comp (measurable_id.prodMk hs.measurable)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=p) (b:=q) |>.prod
    (isCompact_Icc (a:=S p) (b:=S q))).exists_bound_of_continuousOn hc.continuousOn
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=Bayes.source) measurableSet_Icc] with x hx
  exact hC (x,S x) ⟨hx,hs hx.1,hs hx.2⟩

theorem scan_int (hs : Monotone S) (l : List Edge) (a : Side) (z p q : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (g : Local → Local) :
    IntegrableOn (fun x => (g (scan (f x) l z a)).paid x (S x)) (Icc p q) Bayes.source := by
  induction l generalizing z a with
  | nil => exact integrable_local (g (localGroup z a (vacant z))) hs p q
  | cons e t ih =>
    have hu := integrable_local (g (localGroup e.z a (forward e))) hs p q
    have hv := ih (backward e) e.w
    unfold IntegrableOn at hu hv
    have hm : MeasurableSet {x | f x ≤ e.q} := measurableSet_le hf measurable_const
    have he := Integrable.piecewise hm hu.integrableOn hv.integrableOn
    unfold IntegrableOn
    have heq : (fun x => (g (scan (f x) (e::t) z a)).paid x (S x)) = {x | f x ≤ e.q}.piecewise
        (fun x => (g (localGroup e.z a (forward e))).paid x (S x))
        (fun x => (g (scan (f x) t e.w (backward e))).paid x (S x)) := by
      funext x
      simp only [Set.piecewise,mem_ofPred_eq,scan]
      split <;> rfl
    rw [heq]
    exact he

theorem integrable_locals (hs : Monotone S) (l r : List Edge) (p q : ℝ) :
    IntegrableOn (fun x => (locals l r x).paid x (S x)) (retained p q l r) Bayes.source := by
  cases l with
  | nil => exact integrable_local _ hs _ _
  | cons e t =>
    cases r with
    | nil => exact integrable_local _ hs _ _
    | cons a u =>
      have hl := scan_int hs u (backward a) a.w (-endpoint (a::u) (-p)) (endpoint (e::t) q)
        (fun x => -x) measurable_neg flip
      have hr := scan_int hs (e::t) (neg (forward a)) e.z (-endpoint (a::u) (-p)) (endpoint (e::t) q)
        id measurable_id id
      unfold IntegrableOn at hl hr
      have he := Integrable.piecewise (s:=Iio e.p) measurableSet_Iio hl.integrableOn hr.integrableOn
      unfold IntegrableOn
      have heq : (fun x => (locals (e::t) (a::u) x).paid x (S x)) = (Iio e.p).piecewise
          (fun x => (flip (scan (-x) u a.w (backward a))).paid x (S x))
          (fun x => (scan x (e::t) e.z (neg (forward a))).paid x (S x)) := by
        funext x
        simp only [Set.piecewise,mem_Iio,locals]
        split <;> rfl
      rw [heq]
      exact he

def prediction (l r : List Edge) (x : ℝ) := (locals l r x).predict x

#print axioms integrable_locals
end AppendixE.Price
