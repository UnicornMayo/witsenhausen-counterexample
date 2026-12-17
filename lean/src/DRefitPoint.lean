import DOverlap

/-! The posterior square identity and the cost of pooling two fitted
estimators, before integration over observations. -/
noncomputable section
namespace AppendixD.Overlap
open AppendixA Bayes MeasureTheory Real Set
set_option maxHeartbeats 1400000

def square (S g : ℝ → ℝ) (p : ℝ × ℝ) :=
  (g p.2-S p.1)^2 * lk S p.2 p.1

def loss (μ : Measure ℝ) (S g : ℝ → ℝ) (y : ℝ) :=
  ∫ x, square S g (x,y) ∂μ

def joint (μ : Measure ℝ) (S g : ℝ → ℝ) :=
  Integrable (square S g) (μ.prod volume)

def pooled (μ ν : Measure ℝ) (S T : ℝ → ℝ) (y : ℝ) :=
  (den μ S y*mean μ S y+den ν T y*mean ν T y)/(den μ S y+den ν T y)

theorem square_nonneg (S g : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ square S g p :=
  mul_nonneg (sq_nonneg _) (lk_pos _ _ _).le

theorem loss_nonneg (μ : Measure ℝ) (S g : ℝ → ℝ) (y : ℝ) :
    0 ≤ loss μ S g y := integral_nonneg fun _ => square_nonneg _ _ _

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {S T g h : ℝ → ℝ} {y : ℝ}

theorem square_meas (hs : Measurable S) (hg : Measurable g) : Measurable (square S g) := by
  unfold square lk phi
  fun_prop

theorem loss_meas (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : Measurable S) (hg : Measurable g) :
    Measurable (loss μ S g) :=
  (square_meas hs hg).stronglyMeasurable.integral_prod_left'.measurable

theorem pool_meas (hm : 0 < μ univ) (hn : 0 < ν univ)
    (hs : Measurable S) (ht : Measurable T) : Measurable (pooled μ ν S T) :=
  (((den_meas hm hs).mul (mean_meas hm hs)).add
    ((den_meas hn ht).mul (mean_meas hn ht))).div ((den_meas hm hs).add (den_meas hn ht))

theorem change_estimator (hm : 0 < μ univ) (hs : Measurable S)
    (hi : Integrable (fun x => square S g (x,y)) μ) (H : ℝ → ℝ) :
    Integrable (fun x => square S H (x,y)) μ ∧
    loss μ S H y = loss μ S g y +
      ((H y-mean μ S y)^2-(g y-mean μ S y)^2)*den μ S y := by
  have hi' := (lk_int (ν:=μ) hs y).const_mul (H y^2-g y^2)
  have hj := (first_int (μ:=μ) hs y).const_mul (2*(g y-H y))
  have he : (fun x => square S H (x,y)) = (fun x => square S g (x,y)) +
      (fun x => (H y^2-g y^2)*lk S y x) +
      (fun x => 2*(g y-H y)*(S x*lk S y x)) := by
    funext x
    dsimp only [Pi.add_apply,square]
    ring
  unfold loss
  rw [he]
  refine ⟨(hi.add hi').add hj,?_⟩
  rw [integral_add' (hi.add hi') hj,integral_add' hi hi',integral_const_mul,
    integral_const_mul,← mean_mul hm hs]
  unfold den
  ring

theorem pool_squares {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    ((p*a+q*b)/(p+q)-a)^2*p + ((p*a+q*b)/(p+q)-b)^2*q =
      (b-a)^2*(p*q/(p+q)) := by
  field_simp
  ring

theorem point_compare (hm : 0 < μ univ) (hn : 0 < ν univ)
    (hs : Measurable S) (ht : Measurable T)
    (hi : Integrable (fun x => square S g (x,y)) μ)
    (hj : Integrable (fun x => square T h (x,y)) ν) :
    Integrable (fun x => square S (pooled μ ν S T) (x,y)) μ ∧
    Integrable (fun x => square T (pooled μ ν S T) (x,y)) ν ∧
    loss μ S (pooled μ ν S T) y + loss ν T (pooled μ ν S T) y ≤
      loss μ S g y + loss ν T h y + charge μ ν S T y := by
  obtain ⟨hi',he⟩ := change_estimator hm hs hi (pooled μ ν S T)
  obtain ⟨hj',he'⟩ := change_estimator hn ht hj (pooled μ ν S T)
  have hp := pos hm hs y
  have hq := pos hn ht y
  refine ⟨hi',hj',?_⟩
  rw [he,he',charge,← pool_squares hp hq]
  unfold pooled
  linarith only [mul_nonneg (sq_nonneg (g y-mean μ S y)) hp.le,
    mul_nonneg (sq_nonneg (h y-mean ν T y)) hq.le]

end AppendixD.Overlap
