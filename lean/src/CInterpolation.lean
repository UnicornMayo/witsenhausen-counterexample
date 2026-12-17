import CMesh

open AppendixC.Source Finset
noncomputable section
namespace GridTransfer
variable {Ω I E N : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype N]
variable {η ν a : ℝ} {B : Book Ω I E η ν}

def two (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) : Law Bool where
  w b := if b then t else 1-t
  nonneg b := by cases b; exact sub_nonneg.mpr ht.2; exact ht.1
  total := by simp

lemma two_mean {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (f : Bool → ℝ) :
    (two t ht).avg f = (1-t)*f false+t*f true := by simp [Law.avg,two,add_comm]

/-- Ordinary barycentric hats on a cell containing no site in its interior.
The endpoints may coincide for a state at a node. -/
def Path.linearMesh (P : Path B a) (nodes : N → ℝ) (hat : N → ℝ) (i j : N)
    {x h t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (horder : nodes i ≤ nodes j) (hstep : nodes j - nodes i ≤ h)
    (hx : x = (1-t)*nodes i+t*nodes j)
    (hw : ∀ f : N → ℝ, (∑ k, hat k*f k) = (1-t)*f i+t*f j)
    (hcell : ∀ o k, P.Z o k ≤ nodes i ∨ nodes j ≤ P.Z o k)
    (hinner : nodes i = nodes j ∨ (nodes i < x ∧ x < nodes j)) :
    P.Mesh nodes x h hat where
  law := two t ht
  idx b := if b then j else i
  weights f := by rw [two_mean,hw]; rfl
  draw := by
    constructor
    · rw [two_mean,hx]; rfl
    · intro u v
      cases u <;> cases v <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  sides := by
    intro o k b
    rcases hinner with he|⟨hl,hr⟩
    · have hh : x = nodes j := by rw [hx,he]; ring
      cases b <;> simp [he,hh]
    rcases hcell o k with hh|hh <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> intro <;> linarith

/-- Any integer-valued common draw interpolates between neighboring
integer prices. There is no continuity assumption on the price table. -/
theorem spacing {p : Law Ω} {d : ℝ} {idx : Ω → ℤ} (F : ℤ → ℝ) (cost : Ω → ℝ)
    (hη : 0 < η) (h : Draw p η d (fun i => η * (idx i:ℝ)))
    (hf : ∀ i, F (idx i) ≤ cost i) :
    ∃ k : ℤ, (k:ℝ) ≤ d/η ∧ d/η ≤ (k:ℝ)+1 ∧
      (1-(d/η-k))*F k+(d/η-k)*F (k+1) ≤ p.avg cost := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ idx (exists_point p)
  have hu (i : Ω) : (idx i:ℝ) ≤ (idx j:ℝ)+1 := by
    apply le_of_mul_le_mul_left _ hη
    linarith only [h.diam i j]
  have hl := law_floor p (f := fun i => (idx i:ℝ)) (c := (idx j:ℝ))
    (fun i => by exact_mod_cast hj i (mem_univ _))
  have hb := p.mono (g := fun _ => (idx j:ℝ)+1) hu
  rw [avg_const] at hb
  have hm := h.mean
  rw [avg_scale] at hm
  have he : d/η = p.avg (fun i => (idx i:ℝ)) :=
    (div_eq_iff hη.ne').mpr (by rw [← hm,mul_comm])
  refine ⟨idx j,he.symm ▸ hl,he.symm ▸ hb,interpolate_gap F cost hη h.mean ?_ hf⟩
  intro i
  have hm' : idx i ≤ idx j + 1 := by exact_mod_cast hu i
  have := hj i (mem_univ _)
  omega

/-- The restricted measure and a nonnegative downward rounding recover the
specific numerical margin in the archived comparison. -/
theorem margin_specialization :
    margin 0.04 (1/20) (1/80) (1/100) (1999871702/2000000000) = 0.00002720399 := by
  norm_num [margin]
end GridTransfer
