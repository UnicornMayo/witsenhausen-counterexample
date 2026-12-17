import EExact

/-! Positivity on a half-plane. Each coefficient in the first variable
is checked on the two half-lines and three unit intervals in the second
variable. In particular there is no bound on the observation variable. -/
noncomputable section
namespace AppendixE.HalfPlane
open Sign
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000

def nonneg (s : Z) := s.all (fun a => decide (0 ≤ a))

theorem nn {z : ℝ} {s : Z} (hz : 0 ≤ z) (h : nonneg s = true) : 0 ≤ Sign.read z s := by
  induction s with
  | nil => simp [Sign.read]
  | cons a t ih =>
    simp only [nonneg,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1 : (0:ℝ) ≤ a) (mul_nonneg hz (ih h.2))

def hom (a b c : ℤ) : Z → Z × Z
  | [] => ([],[1])
  | x::t =>
    let k := hom a b c t
    (Sign.add (Sign.scale x (lin 1 c k.2)) (lin a b k.1),lin 1 c k.2)

theorem hom_spec (a b c : ℤ) (s : Z) (y z : ℝ) (he : a+b*z=y*(1+c*z)) :
    Sign.read z (hom a b c s).1 = Sign.read y s*(1+c*z)^s.length ∧
    Sign.read z (hom a b c s).2 = (1+c*z)^s.length := by
  induction s with
  | nil => simp [hom,Sign.read]
  | cons x t ih =>
    simp only [hom,read_add,read_scale,read_lin,Sign.read,Int.cast_one,ih.1,ih.2,
      List.length_cons,pow_succ,he]
    constructor <;> ring

def test (a b c : ℤ) (s : Z) := nonneg (hom a b c s).1

theorem on_cell {a b c : ℤ} {s : Z} {y z : ℝ} (ht : test a b c s = true)
    (hz : 0 ≤ z) (hc : 0 ≤ c) (he : a+b*z=y*(1+c*z)) : 0 ≤ Sign.read y s := by
  have hh := nn (s:=(hom a b c s).1) hz ht
  rw [(hom_spec a b c s y z he).1] at hh
  exact nonneg_of_mul_nonneg_left hh (by positivity)

theorem between {a : ℤ} {s : Z} {y : ℝ} (ht : test a (a-1) 1 s = true)
    (hl : (a:ℝ)-1 < y) (hu : y ≤ a) : 0 ≤ Sign.read y s := by
  have hp : 0 < y-a+1 := by linarith
  refine on_cell ht (div_nonneg (sub_nonneg.mpr hu) hp.le) (by decide) ?_
  push_cast
  field_simp
  ring

def entire (s : Z) :=
  nonneg s && test 0 (-1) 1 s && test (-1) (-2) 1 s &&
    test (-2) (-3) 1 s && test (-3) (-1) 0 s

theorem entire_spec {s : Z} (ht : entire s = true) (y : ℝ) : 0 ≤ Sign.read y s := by
  simp only [entire,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := ht
  rcases _root_.le_total 0 y with h|h
  · exact nn h h0
  rcases lt_or_ge (-1) y with hh|hh
  · exact between (a:=0) h1 (by push_cast;linarith) (by simpa)
  rcases lt_or_ge (-2) y with hi|hi
  · exact between (a:=-1) h2 (by push_cast;linarith) (by push_cast;linarith)
  rcases lt_or_ge (-3) y with hj|hj
  · exact between (a:=-2) h3 (by push_cast;linarith) (by push_cast;linarith)
  exact on_cell h4 (show 0 ≤ -3-y by linarith) (by decide) (by push_cast;ring)

def eval (x y : ℝ) : Grid → ℝ
  | [] => 0
  | a::t => Sign.read y a + x*eval x y t

theorem valid {x : ℝ} (hx : 0 ≤ x) (y : ℝ) {s : Grid} (ht : s.all entire = true) :
    0 ≤ eval x y s := by
  induction s with
  | nil => simp [eval]
  | cons a t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ht
    exact add_nonneg (entire_spec ht.1 y) (mul_nonneg hx (ih ht.2))

#print axioms valid
end AppendixE.HalfPlane
