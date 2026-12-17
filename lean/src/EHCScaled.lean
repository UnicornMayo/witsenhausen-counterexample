import EHCModel
import EFitLoopFinish

/-! Exact integer-power balancing. The two recurrence factors have
bounded size at high indices and the physical output is unchanged. -/
noncomputable section
namespace AppendixE.Series.Numeric.Balanced
open Fit Fit.Loop Thermal
set_option maxHeartbeats 3000000
set_option maxRecDepth 8800

variable {α : Type*}

def tagged (g : ℕ) (C : Relation α) : Relation (α × ℕ) := fun a t => C a.1 ((g:ℝ)^a.2*t)
def plain (a : α) : α × ℕ := (a,0)
def seq (p : ℕ → α) (i : ℕ) := (p i,i)

theorem tag_plain {g : ℕ} {C : Relation α} {a : α} {t : ℝ} :
    tagged g C (plain a) t ↔ C a t := by simp [tagged,plain]

structure Steps (g : ℕ) (C : Relation α) (A B : α) (p : ℕ → α) : Prop where
  init : C (p 0) 1
  first : ∀ x, C A x → C (p 1) ((g:ℝ)*x)
  step : ∀ i, i+2 ≤ 76 → ∀ x, C A x → ∀ y, C B y →
    ∀ t, C (p (i+1)) t → ∀ z, C (p i) z →
    C (p (i+2)) (((g:ℝ)*x*t+(g:ℝ)^2*y*z)/(i+2:ℝ))

variable {g : ℕ} {C : Relation α} {A B v u : α} {p q r s : ℕ → α} {d L : ℝ} {k : ℕ}
  {a : Arg} {t : List R} {caps : Caps} {c err : ℚ}

theorem Steps.trace (h : Steps g C A B p) :
    Trace (tagged g C) (plain A) (plain B) (seq p) 76 := by
  constructor
  · exact tag_plain.mpr h.init
  · intro x hx
    simpa only [tagged,seq,pow_one] using h.first x (tag_plain.mp hx)
  intro i hi x hx y hy z hz w hw
  have hh := h.step i hi x (tag_plain.mp hx) y (tag_plain.mp hy)
    ((g:ℝ)^(i+1)*z) hz ((g:ℝ)^i*w) hw
  change C (p (i+2)) ((g:ℝ)^(i+2)*((x*z+y*w)/(↑(i+2:ℕ):ℝ)))
  convert hh using 1
  push_cast
  rw [pow_succ,pow_succ]
  ring

def Limits (g : ℕ) (caps : Caps) (C : Relation α) (A B : α) (p : ℕ → α) :=
  Bounded C A caps.A ∧ Bounded C B caps.B ∧
  Bounded C (p 76) ((g:ℝ)^76*(caps.last:ℝ)) ∧
  Bounded C (p 75) ((g:ℝ)^75*(caps.old:ℝ))

variable [NeZero g]

theorem Limits.valid (h : Limits g caps C A B p) :
    caps.Valid (tagged g C) (plain A) (plain B) (seq p) 76 := by
  have hpos : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hh {x t : ℝ} (j : ℕ) (h : |(g:ℝ)^j*x| ≤ (g:ℝ)^j*t) : |x| ≤ t := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (g:ℝ)^j)] at h
    exact le_of_mul_le_mul_left h (by positivity)
  exact ⟨fun x hx => h.1 x (tag_plain.mp hx),fun y hy => h.2.1 y (tag_plain.mp hy),
    fun z hz => hh 76 (h.2.2.1 _ hz),fun w hw => hh 75 (h.2.2.2 _ hw)⟩

def scaled (g : ℕ) (t : List R) (i k : ℕ) :=
  (rowValue t (i+k)).div (g^i)

theorem scaled_hit (h : a.Verified t) (hk : k < 6) (i : ℕ) (hi : i ≤ 76) :
    Hit (scaled g t i k) (center (val a.d) (val a.l) (i+k)/(g:ℝ)^i) := by
  have hpos : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hh := (h.2 (i+k) (by omega)).div (show 0 < g^i by positivity)
  push_cast at hh
  exact hh

theorem Steps.fold (h : a.Verified t) (hk : k < 6)
    (h₀ : C (s 0) 0)
    (hc : ∀ i ≤ 76, ∀ z, Hit (scaled g t i k) z → C (q i) z)
    (hm : ∀ i ≤ 76, Binary C (p i) (q i) (r i) (· * ·))
    (ha : ∀ i ≤ 76, Binary C (s i) (r i) (s (i+1)) (· + ·)) :
    Fold (tagged g C) (seq p) (plain ∘ s) 76
      fun i x => x*center (val a.d) (val a.l) (i+k) := by
  refine ⟨tag_plain.mpr h₀,?_⟩
  intro i hi x hx y hy
  have hh := hm i hi ((g:ℝ)^i*y) hy _ (hc i hi _ (scaled_hit h hk i hi))
  dsimp only at hh
  have hpos : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hg : (g:ℝ) ≠ 0 := by positivity
  rw [show (g:ℝ)^i*y*(center (val a.d) (val a.l) (i+k)/(g:ℝ)^i)=
    y*center (val a.d) (val a.l) (i+k) by field_simp] at hh
  exact tag_plain.mpr (ha i hi _ (tag_plain.mp hx) _ hh)

theorem heat (h : a.Verified t) (hk : k < 6)
    (tr : Steps g C A B p) (hd : 0 < d)
    (hx : C A ((val a.l-L)/val a.d)) (hy : C B ((d/val a.d)^2-1))
    (hb : Limits g caps C A B p) (he : caps.Heat 76 k c err)
    (h₀ : C (s 0) 0)
    (hc : ∀ i ≤ 76, ∀ z, Hit (scaled g t i k) z → C (q i) z)
    (hm : ∀ i ≤ 76, Binary C (p i) (q i) (r i) (· * ·))
    (ha : ∀ i ≤ 76, Binary C (s i) (r i) (s (i+1)) (· + ·))
    (hw : Widen C (s 77) u err)
    (hs : Unary C u v (· / (val a.d)^(k+1))) : C v (Series.heat d L k) := by
  apply tag_plain.mp
  refine tr.trace.heat h.1 hd (tag_plain.mpr hx) (tag_plain.mpr hy) hb.valid he
    (Steps.fold h hk h₀ hc hm ha) (u:=plain u) ?_ ?_
  · exact fun x hx y hy => tag_plain.mpr (hw x (tag_plain.mp hx) y hy)
  exact fun x hx => tag_plain.mpr (hs x (tag_plain.mp hx))

#print axioms heat
end AppendixE.Series.Numeric.Balanced
