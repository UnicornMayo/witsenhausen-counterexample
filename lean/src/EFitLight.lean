import EFitBase
import EFitPoly

/-! Polynomial growth under the Gaussian weight. -/
noncomputable section
namespace AppendixE.Fit
open MeasureTheory Filter Topology Real AppendixA
set_option maxHeartbeats 2400000

def Flat (w : ℝ → ℝ) := ∀ n : ℕ, Tendsto (fun x => x^n*w x) (cocompact ℝ) (𝓝 0)
def Mod (f : ℝ → ℝ) := ∀ w, Flat w → Flat (fun x => w x*f x)

theorem Flat.vanish {w : ℝ → ℝ} (hw : Flat w) : Tendsto w (cocompact ℝ) (𝓝 0) := by
  simpa using hw 0

theorem flat_phi : Flat phi := fun n => Free.vanish n

variable {F G : ℝ → ℝ}
theorem Mod.id : Mod (fun x => x) := by
  intro w hw n
  exact (hw (n+1)).congr fun x => by simp only [pow_succ]; ring

theorem Mod.const (a : ℝ) : Mod (fun _ => a) := by
  intro w hw n
  have hh := (hw n).mul_const a
  rw [zero_mul] at hh
  exact hh.congr fun x => mul_assoc _ _ _

theorem Mod.add (hf : Mod F) (hg : Mod G) : Mod (fun x => F x + G x) := by
  intro w hw n
  have h := (hf w hw n).add (hg w hw n)
  rw [add_zero] at h
  exact h.congr fun x => by ring

theorem Mod.sub (hf : Mod F) (hg : Mod G) : Mod (fun x => F x - G x) := by
  intro w hw n
  have h := (hf w hw n).sub (hg w hw n)
  rw [sub_zero] at h
  exact h.congr fun x => by ring

theorem Mod.mul (hf : Mod F) (hg : Mod G) : Mod (fun x => F x * G x) := by
  intro w hw n
  exact (hg _ (hf w hw) n).congr fun x => by ring

theorem Mod.div (hf : Mod F) (b : ℝ) : Mod (fun x => F x / b) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (Mod.const _)

theorem Mod.pow (hf : Mod F) (n : ℕ) : Mod (fun x => F x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Mod.const 1)
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

theorem Mod.unit (hn : ∀ x, 0 ≤ F x) (hu : ∀ x, F x ≤ 1) : Mod F := by
  intro w hw n
  apply squeeze_zero_norm (a:=fun x => ‖x^n*w x‖)
  · intro x
    rw [← mul_assoc,norm_mul,Real.norm_of_nonneg (hn x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu x)
  simpa using (hw n).norm

theorem mod_f (t v : ℝ) : Mod (f t v) :=
  (((((Mod.id.pow 2).sub (Mod.const (1))).div 2).add ((Mod.const (t)).mul (((Mod.id.pow 3).sub ((Mod.const (3)).mul Mod.id)).div 6))).add ((Mod.const (v)).mul ((((Mod.id.pow 4).sub ((Mod.const (6)).mul (Mod.id.pow 2))).add (Mod.const (3))).div 24)))
theorem mod_fp (t v : ℝ) : Mod (fp t v) :=
  ((Mod.id.add ((Mod.const (t)).mul (((Mod.id.pow 2).sub (Mod.const (1))).div 2))).add ((Mod.const (v)).mul (((Mod.id.pow 3).sub ((Mod.const (3)).mul Mod.id)).div 6)))
theorem mod_Q (t v : ℝ) : Mod (Q t v) :=
  (((((Mod.id.add ((Mod.const (t)).mul ((Mod.id.pow 2).add (Mod.const (1))))).add (((Mod.const (v)).mul (Mod.id.pow 3)).div 3)).add ((Mod.const (t ^ 2 / 4)).mul ((Mod.id.pow 3).add Mod.id))).add ((Mod.const (t * v / 6)).mul ((Mod.id.pow 4).add (Mod.const (3))))).add ((Mod.const (v ^ 2 / 36)).mul (((Mod.id.pow 5).sub (Mod.id.pow 3)).add ((Mod.const (6)).mul Mod.id))))
theorem mod_W : Mod (W ) :=
  ((((((((((((((((((Mod.const (-57878000)).mul (Mod.id.pow 0)).add ((Mod.const (46206735)).mul (Mod.id.pow 1))).sub ((Mod.const (28938992)).mul (Mod.id.pow 2))).add ((Mod.const (15402205)).mul (Mod.id.pow 3))).sub ((Mod.const (7234608)).mul (Mod.id.pow 4))).add ((Mod.const (3080077)).mul (Mod.id.pow 5))).sub ((Mod.const (1205040)).mul (Mod.id.pow 6))).add ((Mod.const (438867)).mul (Mod.id.pow 7))).sub ((Mod.const (149200)).mul (Mod.id.pow 8))).add ((Mod.const (47333)).mul (Mod.id.pow 9))).sub ((Mod.const (13776)).mul (Mod.id.pow 10))).add ((Mod.const (3575)).mul (Mod.id.pow 11))).sub ((Mod.const (784)).mul (Mod.id.pow 12))).add ((Mod.const (135)).mul (Mod.id.pow 13))).sub ((Mod.const (16)).mul (Mod.id.pow 14))).add ((Mod.const (1)).mul (Mod.id.pow 15))).div 46206736)
theorem mod_flip (d t v : ℝ) : Mod (fun x => f t v (d-x)) :=
  (((((((Mod.const (d)).sub Mod.id).pow 2).sub (Mod.const (1))).div 2).add ((Mod.const (t)).mul (((((Mod.const (d)).sub Mod.id).pow 3).sub ((Mod.const (3)).mul ((Mod.const (d)).sub Mod.id))).div 6))).add ((Mod.const (v)).mul ((((((Mod.const (d)).sub Mod.id).pow 4).sub ((Mod.const (6)).mul (((Mod.const (d)).sub Mod.id).pow 2))).add (Mod.const (3))).div 24)))
theorem mod_flip' (d t v : ℝ) : Mod (fun x => fp t v (d-x)) :=
  ((((Mod.const (d)).sub Mod.id).add ((Mod.const (t)).mul (((((Mod.const (d)).sub Mod.id).pow 2).sub (Mod.const (1))).div 2))).add ((Mod.const (v)).mul (((((Mod.const (d)).sub Mod.id).pow 3).sub ((Mod.const (3)).mul ((Mod.const (d)).sub Mod.id))).div 6)))

end AppendixE.Fit
