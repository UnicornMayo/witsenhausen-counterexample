import EEndInverse
import EEndCurvature

/-! Lemma E.4 for any finite number of switches. Only the directional
Hessian on the selected segment is needed. The theorem also covers
a C¹ function that is piecewise C² along this segment. -/
noncomputable section
namespace AppendixE.End
open Set
set_option maxHeartbeats 1700000
variable {ι : Type*} [Fintype ι] {G γ : ℝ → ℝ}
variable {g r a b z l u C : ι → ℝ}

/-- Objective evaluated on the line segment in mass coordinates. -/
def path (G : ℝ → ℝ) (J : (ι → ℝ) → ℝ) (a b : ι → ℝ) (t : ℝ) :=
  J (fun i => coord G (a i) (b i) t)

def model (G γ : ℝ → ℝ) (a b g r : ι → ℝ) (t : ℝ) :=
  ∑ i, (g i*(G (b i)-G (a i))*t + r i*D γ (cut G (a i) (b i) t) (a i))

def slope (G : ℝ → ℝ) (a b g r : ι → ℝ) (t : ℝ) :=
  ∑ i, (g i*(G (b i)-G (a i)) +
    r i*((cut G (a i) (b i) t-a i)*(G (b i)-G (a i))))

def lower (G γ : ℝ → ℝ) (a b r : ι → ℝ) (t : ℝ) :=
  ∑ i, r i*(G (b i)-G (a i))^2 / γ (cut G (a i) (b i) t)

theorem Cdf.model_deriv (h : Cdf G γ) (a b g r : ι → ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (model G γ a b g r) (slope G a b g r t) t := by
  unfold model slope
  apply HasDerivAt.fun_sum
  intro i _
  exact ((((hasDerivAt_id' t).const_mul (g i*(G (b i)-G (a i)))).add
    ((h.pathD (a i) (b i) ht).const_mul (r i)))).congr_deriv (by ring)

theorem Cdf.slope_deriv (h : Cdf G γ) (a b g r : ι → ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (slope G a b g r) (lower G γ a b r t) t := by
  unfold slope lower
  apply HasDerivAt.fun_sum
  intro i _
  exact (((((h.cut_has (a i) (b i) ht).sub_const (a i)).mul_const (G (b i)-G (a i))).const_mul (r i)).const_add
    (g i*(G (b i)-G (a i)))).congr_deriv (by ring)

structure Directional (G γ : ℝ → ℝ) (J : (ι → ℝ) → ℝ) (a b g r : ι → ℝ) : Prop where
  along : ∃ (j : ℝ → ℝ) (s : Finset ℝ),
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (path G J a b) (j t) t) ∧
    ContinuousOn j (Icc 0 1) ∧
    j 0 = ∑ i, g i*(G (b i)-G (a i)) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, t ∉ s →
      ∃ d, HasDerivAt j d t ∧ lower G γ a b r t ≤ d

variable {J : (ι → ℝ) → ℝ}

theorem Cdf.project (h : Cdf G γ) (hf : Directional G γ J a b g r) :
    J (G ∘ a) + ∑ i, (g i*(G (b i)-G (a i)) + r i*D γ (b i) (a i)) ≤ J (G ∘ b) := by
  obtain ⟨j,s,hj,hc,hz,hd⟩ := hf.along
  have ht := tangent_difference s hj (fun _ hu => h.model_deriv a b g r hu) hc
    (fun _ hu => h.slope_deriv a b g r hu) hd (by simp [hz,slope,cut,coord,h.inv])
  have h0 : model G γ a b g r 0 = 0 := by simp [model,cut,coord,h.inv,D]
  have h1 (i : ι) : coord G (a i) (b i) 1 = G (b i) := by unfold coord; ring
  rw [h0,sub_zero] at ht
  simpa only [path,model,cut,h1,h.inv,show ∀ i, coord G (a i) (b i) 0 = G (a i) by
    intro i; unfold coord; ring,mul_one,Function.comp_def] using! ht

theorem cut_motion (h : Cdf G γ) (hf : Directional G γ J a b g r)
    (ha : ∀ i, a i ∈ Icc (l i) (u i)) (hb : ∀ i, b i ∈ Icc (l i) (u i))
    (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 ≤ C i)
    (hp : ∀ i, z i = proj (l i) (u i) (a i) (g i) (r i))
    (hi : ∀ i, Initial G (a i) (z i) (C i)) :
    J (G ∘ a) - (∑ i, C i*(g i)^2/(2*r i)) + (∑ i, r i*D γ (b i) (z i)) ≤ J (G ∘ b) := by
  have he := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => h.debit (hr i) (ha i) (hb i) (hp i) (hc i) (hi i))
  rw [Finset.sum_sub_distrib] at he
  linarith only [he,h.project hf]

#print axioms Cdf.project
#print axioms cut_motion
end AppendixE.End
