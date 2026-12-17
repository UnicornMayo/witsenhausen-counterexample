import EPackValue

/-! An integer test for a signed and truncated product. The output
grid t may be rounded, rescaled or of lower degree. All omitted
and rounded coefficients are accounted for by the residual e. -/
noncomputable section
namespace AppendixE.Pack
open Sign Real
set_option maxHeartbeats 1900000
variable {B m n W i j N : ℕ} {p q t e : Grid} {d : ℤ}

theorem Rep.bound {u r : ℤ} {a : Eval} (h : Rep B N u r a)
    (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) : |a f| ≤ r := by
  induction h with
  | zero => simp
  | @atom i w _ =>
    simp only [abs_mul,Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf _)
  | add _ _ ih ik =>
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ih ik)

theorem surface_bound (hp : box m n p) (x y : ℝ) :
    |surface x y 0 p| ≤ (wt p:ℝ)/4 := by
  let W := 2*m+1
  have hh := rep_grid (B:=2) (W:=W) (N:=idx W (2*m) (2*n)+1) (j:=0) p hp.2
    (by simpa using hp.1) (Nat.lt_succ_self _)
  have hu := hh.bound (basis m n W x y) (fun k => by
    rw [basis,abs_mul]
    exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _))
  rw [output (Nat.lt_succ_self _) hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hu
  linarith only [hu]

def Check (B m n : ℕ) (p q t e : Grid) (d : ℤ) : Prop :=
  let W := 4*m+1
  box m n p ∧ box m n q ∧ box (2*m) (2*n) t ∧ box (2*m) (2*n) e ∧
  wt p * wt q + (|d| * wt t + wt e) < B ∧
  code B m n W 0 p * code B m n W 0 q =
    d*code B (2*m) (2*n) W 0 t + code B (2*m) (2*n) W 0 e

instance : Decidable (Check B m n p q t e d) := by unfold Check; dsimp only; infer_instance

theorem identity (h : Check B m n p q t e d) (x y : ℝ) :
    4*surface x y 0 p*surface x y 0 q - d*surface x y 0 t = surface x y 0 e := by
  let W := 4*m+1
  let k := idx W (2*m) (2*n)+1
  have hr (s : Grid) (hs : box m n s) :
      Rep B k (code B m n W 0 s) (wt s) (grid m n W 0 s) :=
    rep_grid s hs.2 (by simpa using hs.1) (Nat.lt_succ_self _)
  have hv (s : Grid) (hs : box (2*m) (2*n) s) :
      Rep B (k+k) (code B (2*m) (2*n) W 0 s) (wt s) (grid (2*m) (2*n) W 0 s) := by
    refine rep_grid s hs.2 (by simpa using hs.1) ?_
    unfold k idx
    rw [show W*(2*(2*n))=2*(W*(2*n)) by ring]
    omega
  obtain ⟨h₁,h₂,h₃,h₄,hm,ha⟩ := h
  have he := ((hr p h₁).product (hr q h₂)).identical (((hv t h₃).scale d).add (hv e h₄))
    ha hm (basis (2*m) (2*n) W x y)
  have hw : 4*m < W := Nat.lt_succ_self _
  have hw' : 2*(2*m)<W := by omega
  simp only [product_value hw h₁ h₂,output hw' h₃,output hw' h₄] at he
  linarith only [he]

theorem check (h : Check B m n p q t e d) (x y : ℝ) :
    |4*surface x y 0 p*surface x y 0 q - d*surface x y 0 t| ≤ (wt e:ℝ)/4 := by
  rw [identity h]
  exact surface_bound h.2.2.2.1 x y

#print axioms identity
#print axioms check
end AppendixE.Pack
