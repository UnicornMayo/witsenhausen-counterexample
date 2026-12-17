import EFitSite

/-! The local comparison on one actual conditional state law. -/
noncomputable section
namespace AppendixE.Fit.Site
open Real MeasureTheory Set AppendixD AppendixD.Bayes
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {A : Site} {S g : ℝ → ℝ} {m p q : ℝ}

structure Valid (A : Site) : Prop where
  pos : 0 < A.D
  slope : |A.k| ≤ 0.036
  center : |A.z-A.b| ≤ 2.91
  small : A.u ∈ Icc 0 0.00591

theorem Valid.bound (h : A.Valid) (hr : Retained S g m p q A.z) (x : ℝ)
    (hx : x ∈ Ioo p q) : |A.v x| ≤ 0.278 := by
  have ht := hr.spread m ⟨hr.seg.left.le,hr.seg.right.le⟩
  rw [hr.seg.fixed] at ht
  have hd : |x-m| ≤ 4.40 := abs_le.mpr (by constructor <;>
    linarith only [hx.1,hx.2,hr.seg.radii.1,hr.seg.radii.2])
  have hb : |x-A.b| ≤ 4.40+0.375+2.91 := by
    rw [show x-A.b=(x-m)+(m-A.z)+(A.z-A.b) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd ht)) h.center)
  change |A.k*(x-A.b)| ≤ _
  rw [abs_mul]
  exact (mul_le_mul h.slope hb (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem mean (hs : Response S g) (hr : Retained S g m p q A.z) :
    (∫ x, S x-A.z ∂group p q) = 0 := by
  have hl := hr.seg.left.trans hr.seg.right
  let _ := group_prob hl
  have hi : Integrable S (group p q) := ((hr.seg.model hs.analytic).band hs.fit.measurable).int continuous_id
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,hr.mean,groupMean,sub_self]

def Valid.model (h : A.Valid) (hs : Response S g) (hr : Retained S g m p q A.z) :
    Fixed.Model ℝ where
  μ := group p q
  prob := group_prob (hr.seg.left.trans hr.seg.right)
  Y x := S x-A.z
  w := A.v
  mY := hs.fit.measurable.sub_const _
  mw := by unfold v AppendixE.Local.v;fun_prop
  zero := mean hs hr
  r := 0.375
  h := 0.278
  yb := hr.ae
  wb := (group_interior p q).mono (h.bound hr)

theorem moment (hs : Response S g) (hr : Retained S g m p q A.z)
    {o : ℝ} (ho : |o| = 1) :
    (displacement hs hr o ho).ν = ∫ x, (S x-A.z)^2 ∂group p q := by
  have hm : Measurable (fun x => o*(S x-A.z)) := measurable_const.mul (hs.fit.measurable.sub_const _)
  change (∫ t, t^2 ∂(group p q).map (fun x => o*(S x-A.z))) = _
  rw [integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [mul_pow,←sq_abs o,ho,one_pow,one_mul]

theorem aux (M : Fixed.Model ℝ) (h : A.Valid) (hs : Response S g)
    (hr : Retained S g m p q A.z)
    (hm : M = h.model hs hr) :
    (∫ x, Fixed.expense A.L A.R x A.z (M.Y x) ∂M.μ) - (A.L.η + A.R.η)*M.ν^2 ≤
    (∫ x, 0.04*(x-S x)^2 ∂group p q) +
    A.left.gross (displacement hs hr (-1) (by norm_num)) +
    A.right.gross (displacement hs hr 1 (by norm_num)) := by
  have ip (s : Fixed.Side) : Integrable (fun x => s.poly (M.Y x)) M.μ :=
    M.int (fun y _ => s.poly y) (by unfold Fixed.Side.poly; fun_prop)
  have ic : Integrable (fun x => 0.04*(x-A.z-M.Y x)^2) M.μ := by
    have ih : Integrable (fun x => 0.04*(A.b+25*A.D*M.w x-A.z-M.Y x)^2) M.μ :=
      M.int (fun y w => 0.04*(A.b+25*A.D*w-A.z-y)^2) (by fun_prop)
    apply ih.congr
    refine .of_forall fun x => ?_
    have eq : M.w x = A.v x := by rw [hm];rfl
    have hz : A.D*A.v x = 0.04*(x-A.b) := by
      rw [A.v_eq,Fixed.predict,A.den,mul_div_cancel₀ _ h.pos.ne']
    simp only [eq,show A.b+25*A.D*A.v x=x by linarith only [hz]]
  have ih : Integrable (fun x => 0.04*(x-A.z-M.Y x)^2+M.Y x^2) M.μ := ic.add M.iy
  have ij : Integrable (fun x => 0.04*(x-A.z-M.Y x)^2+M.Y x^2+A.L.poly (M.Y x)) M.μ :=
    ih.add (ip A.L)
  unfold Fixed.expense
  rw [integral_add ij (ip A.R),integral_add ih (ip A.L),integral_add ic M.iy]
  have he : (∫ x, 0.04*(x-A.z-M.Y x)^2 ∂M.μ) = ∫ x, 0.04*(x-S x)^2 ∂group p q := by
    rw [hm]
    exact integral_congr_ae (.of_forall fun x => by dsimp only [Valid.model];ring)
  rw [he,A.left.gross_eq (-1) A.αL,A.right.gross_eq 1 A.αR,moment hs hr,moment hs hr]
  have hl := A.left.charge (-1) A.αL M.Y M.μ (displacement hs hr (-1) (by norm_num))
    (by rw [hm];rfl) M.mY (by norm_num)
  have hh := A.right.charge 1 A.αR M.Y M.μ (displacement hs hr 1 (by norm_num))
    (by rw [hm];rfl) M.mY (by norm_num)
  have hv : M.ν = ∫ x, (S x-A.z)^2 ∂group p q := by rw [hm];rfl
  change _ + M.ν + _ + _ - _ ≤ _
  rw [←hv]
  unfold L R
  linarith only [hl,hh]

def W (A : Site) (p q : ℝ) := ∫ x, (A.v x)^2 ∂group p q
def V4 (A : Site) (p q : ℝ) := ∫ x, (A.v x)^4 ∂group p q

theorem retained (h : A.Valid) (hs : Response S g) (hr : Retained S g m p q A.z) :
    (∫ x, A.prior x ∂group p q) + (∫ x, A.quote x ∂group p q) +
    (∫ x, A.data.paid x (S x) ∂group p q) -
      A.mismatch (A.W p q) - A.corrRate * A.V4 p q ≤
    (∫ x, 0.04*(x-S x)^2 ∂group p q) +
    A.left.gross (displacement hs hr (-1) (by norm_num)) +
    A.right.gross (displacement hs hr 1 (by norm_num)) := by
  let M := h.model hs hr
  have hv : M.ν ≤ 0.0107 := by
    change (∫ x, (S x-A.z)^2 ∂group p q) ≤ 0.0107
    rw [hr.mean]
    exact hr.variance.le
  have he := (M.conditional (s:=A.L) (t:=A.R)
    (A.left.setup (-1) A.αL A.u (by norm_num) h.small.2)
    (A.right.setup 1 A.αR A.u (by norm_num) h.small.2)
    h.small.1 (by linarith [h.small.2]) hv (by rw [A.den];exact h.pos)
    id A.b A.z (.of_forall fun x => A.v_eq x)).2
  have hi := he.trans (aux M h hs hr rfl)
  rw [A.den] at hi
  have ht := (A.joint M S rfl rfl).2.2
  apply le_trans _ hi
  change _ ≤ (∫ x, A.prior x ∂group p q) + M.lower A.L A.u + M.lower A.R A.u
  change (∫ x, A.quote x ∂group p q) + (∫ x, A.data.paid x (S x) ∂group p q) -
    A.mismatch (A.W p q) - A.corrRate * A.V4 p q ≤ _ at ht
  linarith only [ht]

#print axioms retained
end AppendixE.Fit.Site
