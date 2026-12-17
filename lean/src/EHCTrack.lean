import EHCRange
import ELaneSeries

/-! Convolution runs once per Taylor step and factor. All six moment
columns use scalar multiplication by a directed constant interval. -/
noncomputable section
namespace AppendixE.Lane
open Fit.Loop Series.Numeric Series.Numeric.Balanced
set_option maxHeartbeats 420000
set_option maxRecDepth 10000

def Format.hTerm (F : Format) (g : ℕ) (a b : Model) :=
  F.term (F.coef g 0 a) (F.coef (g^2:ℕ) 0 b)

def Format.hSum (F : Format) (g : ℕ) (a b : Model) (T : List R) (k : ℕ) : ℕ → Model
  | 0 => F.int 0
  | i+1 => F.plus (F.hSum g a b T k i)
      (F.scaleRange (scaled g T i k) (F.hTerm g a b i))

def Format.hVal (F : Format) (g : ℕ) (a b : Model) (e : Arg) (T : List R) (k : ℕ)
    (err : ℤ) : Model :=
  F.scaleRange (((R.point e.d).inv).pow (k+1))
    (Format.extend (F.hSum g a b T k 77) err)

variable {F : Format} {g k : ℕ} {x y d L : ℝ} {a b : Model} {e : Arg} {T : List R}
  {caps : Caps} {c : ℚ} {err : ℤ}

theorem Format.hSteps (F : Format) (x y : ℝ) (g : ℕ) (a b : Model) :
    Steps g (F.Valid x y) a b (F.hTerm g a b) := by
  have ht := F.trace x y (F.coef g 0 a) (F.coef (g^2:ℕ) 0 b) 76
  refine ⟨ht.init,fun _ hs => ht.first _ (hs.multiple g),?_⟩
  intro i hi t ht' s hs z hz w hw
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,hTerm] using
    ht.step i hi _ (ht'.multiple g) _ (hs.multiple (g^2)) _ hz _ hw

variable [NeZero g]

theorem Format.hFold (F : Format) (x y : ℝ) (g : ℕ) [NeZero g] (a b : Model)
    (h : e.Verified T) (hk : k < 6) :
    Fold (tagged g (F.Valid x y)) (seq (F.hTerm g a b)) (plain ∘ F.hSum g a b T k) 76
      fun i t => t*Series.center (Series.Numeric.val e.d) (Series.Numeric.val e.l) (i+k) := by
  constructor
  · apply tag_plain.mpr
    simp only [hSum]
    simpa only [Int.cast_zero] using (Format.Valid.int (F:=F) (x:=x) (y:=y) 0)
  intro i hi u hu v hv
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hh : F.Valid x y (F.hTerm g a b i) ((g:ℝ)^i*v) := hv
  have hw := hh.scaleInterval (scaled_hit (g:=g) h hk i hi)
  rw [show (g:ℝ)^i*v*(Series.center (Series.Numeric.val e.d) (Series.Numeric.val e.l) (i+k)/(g:ℝ)^i)=
    v*Series.center (Series.Numeric.val e.d) (Series.Numeric.val e.l) (i+k) by field_simp] at hw
  apply tag_plain.mpr
  simp only [hSum]
  exact (tag_plain.mp hu).plus hw

attribute [local irreducible] Format.hSum Format.hTerm Format.hVal Format.Valid

theorem Format.Valid.hVal (h : e.Verified T) (hD : 1 ≤ Series.Numeric.val e.d)
    (hk : k < 6) (hd : 0 < d)
    (ha : F.Valid x y a ((Series.Numeric.val e.l-L)/Series.Numeric.val e.d))
    (hb : F.Valid x y b ((d/Series.Numeric.val e.d)^2-1))
    (hl : Limits g caps (F.Valid x y) a b (F.hTerm g a b))
    (he : caps.Heat 76 k c ((err:ℚ)/F.D)) :
    F.Valid x y (F.hVal g a b e T k err) (Series.heat d L k) := by
  apply (tag_plain (g:=g)).mp
  refine (F.hSteps x y g a b).trace.heat h.1 hd (tag_plain.mpr ha) (tag_plain.mpr hb)
    hl.valid he (F.hFold x y g a b h hk)
    (u:=plain (Format.extend (F.hSum g a b T k 77) err)) ?_ ?_
  · intro t ht s hs
    apply tag_plain.mpr
    apply (tag_plain.mp ht).extend
    have hp : (0:ℝ) < F.D := by exact_mod_cast F.dpos
    push_cast at hs
    exact (le_div_iff₀ hp).mp hs
  intro t ht
  apply tag_plain.mpr
  have hg := (tag_plain.mp ht).scaleInterval (((point e.d).inv hD).pow (k+1))
  rw [div_pow,one_pow,←div_eq_mul_one_div] at hg
  rw [Format.hVal]
  exact hg

#print axioms Format.Valid.hVal
end AppendixE.Lane
