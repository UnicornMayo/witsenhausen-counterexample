import DRay
import DInclusive

/-! D.8. Retain all the existing branch and switch data and sharpen each
recorded spacing and each incoming radius using the common witness. -/
noncomputable section
namespace AppendixD
open AppendixA Set
set_option maxHeartbeats 1800000
variable {S g : ℝ → ℝ} {m n y L U V z w x s t : ℝ}

structure StrictLink (z x w : ℝ) : Prop extends Link z x w where
  strict : 4.90 < w-z ∧ w-z < 8.26

def CentralRadius (m U : ℝ) := 2.38 < U-m ∧ U-m < 4.19
def Entrance (n U : ℝ) := 2.08 < n-U ∧ n-U < 4.35

theorem Junction.sharp (h : Junction S g m n U) (hl : Link z U w)
    (hz : |z-m| < 0.114) (hw : |w-n| < 0.160) :
    StrictLink z U w ∧ CentralRadius m U ∧ (2.38 < n-U ∧ n-U < 4.19) := by
  obtain ⟨s,t,hc,_⟩ := h.limits
  obtain ⟨ha,hb⟩ := abs_lt.mp hz
  obtain ⟨he,hf⟩ := abs_lt.mp hw
  obtain ⟨hg,hh⟩ := hc.located.span
  exact ⟨⟨hl,by constructor <;> linarith⟩,hc.distances⟩

lemma Exterior.abs_shift (h : Exterior S g y L U z) : |z-y| < 0.160 :=
  abs_lt.mpr ⟨h.shift.1,by linarith [h.shift.2]⟩

lemma Exterior.sharp (h : Exterior S g y L U z) (h' : Exterior S g n U V w)
    (hd : Departure g y U s t) (hc : Eligible g y n) (ht : Tie g y n U s t)
    (hf : 5.10 < t-y) (hl : Link z U w) : StrictLink z U w ∧ Entrance n U := by
  have hh := hc.2.2.ub hd.est hd.new ht.inside.2.le
  have hlo : 5.10 < n-y := by linarith
  have hhi := hc.2.1
  have hr := Radii.corners (sub_nonneg.mpr ht.inside.2.le)
    (h:=n-U) (k:=U-y) (by
      have hh' := (ht.fit_right hc.2.2.low le_rfl).2
      unfold Radii.fits at hh' ⊢; linarith) (by linarith) (by linarith)
  have hp := Radii.corners (sub_nonneg.mpr ht.inside.1.le)
    (h:=U-y) (k:=n-U) (by
      have hh' := (ht.fit_left h.seg.center.low le_rfl).2
      unfold Radii.fits at hh' ⊢; linarith) (by linarith) (by linarith)
  obtain ⟨ha,hb⟩ := h.shift
  obtain ⟨he,hf'⟩ := h'.shift
  exact ⟨⟨hl,by constructor <;> linarith⟩,by constructor <;> linarith [hr.1,hp.2]⟩

inductive StrictChain (S g : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℕ → Prop where
  | stop {y L U z s t : ℝ} (row : Exterior S g y L U z) (entry : Entrance y L)
      (exit : Departure g y U s t) (far : 4.03 < t-y)
      (last : Last S g y U z) : StrictChain S g y L U z 0
  | append {y L U z s t n V w : ℝ} {k : ℕ} (row : Exterior S g y L U z) (entry : Entrance y L)
      (exit : Departure g y U s t) (eligible : Eligible g y n)
      (tie : Tie g y n U s t) (step : 5.10 < t-y) (jump : 4.88 < t-s)
      (link : StrictLink z U w) (rest : StrictChain S g n U V w k) :
      StrictChain S g y L U z (k+1)

theorem Chain.sharpen {j : ℕ} (h : Chain S g y L U z j) (hi : Entrance y L) :
    StrictChain S g y L U z j := by
  induction h with
  | stop row exit far last => exact .stop row hi exit far last
  | append row exit hc ht step jump link rest ih =>
    obtain ⟨hl,he⟩ := row.sharp rest.row exit hc ht step link
    exact .append row hi exit hc ht step jump hl (ih he)

inductive StrictRay (S g : ℝ → ℝ) (m L U z : ℝ) : ℕ → Prop where
  | one {n V w : ℝ} {j : ℕ}
      (row : Interior S g m L U z)
      (first : Junction S g m n U) (link : StrictLink z U w)
      (tail : StrictChain S g n U V w j) (cap : j ≤ 2) : StrictRay S g m L U z 1
  | two {n r V W w v : ℝ} {j : ℕ}
      (row : Interior S g m L U z)
      (first : Junction S g m n U) (link : StrictLink z U w)
      (second : Interior S g n U V w)
      (next : Junction S g n r V) (nextLink : StrictLink w V v)
      (tail : StrictChain S g r V W v j) (cap : j ≤ 2) : StrictRay S g m L U z 2

theorem Ray.sharpen {j : ℕ} (h : Ray S g m L U z j) :
    StrictRay S g m L U z j ∧ CentralRadius m U := by
  cases h with
  | one row first link tail cap =>
    obtain ⟨h₁,h₂,h₃⟩ := first.sharp link row.shift tail.row.abs_shift
    exact ⟨.one row first h₁ (tail.sharpen (by constructor <;> linarith [h₃.1,h₃.2])) cap,h₂⟩
  | two row first link second next nextLink tail cap =>
    obtain ⟨h₁,h₂,_⟩ := first.sharp link row.shift (lt_trans second.shift (by norm_num))
    obtain ⟨h₃,_,h₄⟩ := next.sharp nextLink second.shift tail.row.abs_shift
    exact ⟨.two row first h₁ second next h₃
      (tail.sharpen (by constructor <;> linarith [h₄.1,h₄.2])) cap,h₂⟩

def StrictContinued (S g : ℝ → ℝ) (m : ℝ) :=
  ∃ L U z k j, Interior S g m L U z ∧ (2.38 < m-L ∧ m-L < 4.19) ∧
    CentralRadius m U ∧ StrictRay S g m L U z k ∧
    StrictRay (reflect S) (reflect g) (-m) (-U) (-L) (-z) j ∧ (k+j+1=4 ∨ k+j+1=5)

theorem Continued.sharpen (h : Continued S g m) : StrictContinued S g m := by
  obtain ⟨L,U,z,k,j,hi,hr,hl,hj⟩ := h
  obtain ⟨h₁,h₂⟩ := hr.sharpen
  obtain ⟨h₃,h₄⟩ := hl.sharpen
  exact ⟨L,U,z,k,j,hi,by constructor <;> linarith [h₄.1,h₄.2],h₂,h₁,h₃,hj⟩

theorem retain_strict (hS : Response S g) (ho : Force.Optimal S g) (hw : Location g)
    (hc : AppendixB.Center g m) (hm : |m| < 3.50) : StrictContinued S g m :=
  (continuation hS ho hw hc hm).sharpen
end AppendixD
