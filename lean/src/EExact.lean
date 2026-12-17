import EGrid

/-! Reflection for univariate polynomials with rational coefficients.
The integer arrays are in increasing power order. Converting the
proposed Chebyshev residual and comparing every integer coefficient
checks polynomial identities without using a numerical library. -/
noncomputable section
namespace AppendixE.Exact
open Sign Cheb Set
set_option maxHeartbeats 1600000

def mul (q : Z) : Z → Z
  | [] => []
  | a::p => Sign.add (scale a q) (0::mul q p)

theorem read_mul (x : ℝ) (p q : Z) : Sign.read x (mul q p) = Sign.read x p*Sign.read x q := by
  induction p with
  | nil => simp [mul,Sign.read]
  | cons c p ih =>
    rw [mul,read_add,Sign.read,Sign.read,read_scale,ih,Int.cast_zero]
    ring

def expand : Z → Z → Z → Z
  | [], _, _ => []
  | c::s, p, q => Sign.add (scale c p)
    (expand s q (Sign.add (0::scale 2 q) (scale (-1) p)))

theorem toPower {x : ℝ} (hx : x ∈ Icc (-1) 1) (c p q : Z) (i : ℕ)
    (hp : Sign.read x p = T i x) (hq : Sign.read x q = T (i+1) x) :
    Sign.read x (expand c p q) = series x i c := by
  induction c generalizing i p q with
  | nil => rfl
  | cons a c ih =>
    rw [expand,read_add,read_scale,hp,series,ih _ _ (i+1) hq]
    rw [read_add,Sign.read,read_scale,read_scale,hp,hq]
    push_cast
    linarith only [recurrence hx i]

def norm (s : Z) := (s.map Int.natAbs).sum

theorem series_bound (x : ℝ) (i : ℕ) (c : Z) : |series x i c| ≤ (norm c:ℝ) := by
  induction c generalizing i with
  | nil => simp [norm,series]
  | cons a c ih =>
    rw [series]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have ht := add_le_add (mul_le_of_le_one_right (abs_nonneg (a:ℝ)) (bound i x)) (ih (i+1))
    have ha : (a.natAbs:ℝ) = |(a:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    simpa only [norm,List.map_cons,List.sum_cons,Nat.cast_add,ha] using ht

def same (p q : Z) := (Sign.add p (scale (-1) q)).all (fun i => decide (i=0))
theorem same_read (x : ℝ) (p q : Z) (hp : same p q = true) : Sign.read x p = Sign.read x q := by
  have h (s : Z) (hs : s.all (fun i => decide (i=0)) = true) : Sign.read x s = 0 := by
    induction s with
    | nil => rfl
    | cons a t ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
      rw [Sign.read,hs.1,ih hs.2]
      simp
  have he := h _ hp
  rw [read_add,read_scale] at he
  push_cast at he
  linarith

structure Q where
  num : Z
  den : ℕ
  pos : 0 < den

def rat (n : ℤ) (d : ℕ := 1) (h : 0 < d := by decide) : Q := ⟨[n],d,h⟩
def ofCheb (p : Z) (d : ℕ := 1) (h : 0 < d := by decide) : Q :=
  ⟨expand p [1] [0,1],d,h⟩
def X : Q := ⟨[0,1],1,by decide⟩
def plus (p q : Q) : Q := ⟨Sign.add (scale q.den p.num) (scale p.den q.num),p.den*q.den,
  Nat.mul_pos p.pos q.pos⟩
def minus (p q : Q) : Q := ⟨Sign.add (scale q.den p.num) (scale (-(p.den:ℤ)) q.num),p.den*q.den,
  Nat.mul_pos p.pos q.pos⟩
def times (p q : Q) : Q := ⟨mul p.num q.num,p.den*q.den,Nat.mul_pos p.pos q.pos⟩

instance : Add Q := ⟨plus⟩
instance : Sub Q := ⟨minus⟩
instance : Mul Q := ⟨times⟩
def atX (x : ℝ) (p : Q) := Sign.read x p.num / p.den

variable {x : ℝ}
@[simp] theorem at_rat (x : ℝ) (n : ℤ) (d : ℕ) (h : 0 < d) :
    atX x (rat n d h) = n/(d:ℝ) := by simp [atX,rat,Sign.read]
@[simp] theorem at_X (x : ℝ) : atX x X = x := by simp [atX,X,Sign.read]
theorem at_cheb (hx : x ∈ Icc (-1) 1) (p : Z) (d : ℕ) (h : 0 < d) :
    atX x (ofCheb p d h) = series x 0 p / d := by
  unfold atX ofCheb
  rw [toPower hx _ _ _ 0 (by simp [Sign.read]) (by simp [Sign.read,one hx])]

@[simp] theorem at_plus (x : ℝ) (p q : Q) : atX x (p+q) = atX x p + atX x q := by
  change atX x (plus p q) = _
  have hp : (0:ℝ) < p.den := by exact_mod_cast p.pos
  have hq : (0:ℝ) < q.den := by exact_mod_cast q.pos
  simp only [atX,plus,read_add,read_scale]
  push_cast
  field_simp

@[simp] theorem at_minus (x : ℝ) (p q : Q) : atX x (p-q) = atX x p - atX x q := by
  change atX x (minus p q) = _
  have hp : (0:ℝ) < p.den := by exact_mod_cast p.pos
  have hq : (0:ℝ) < q.den := by exact_mod_cast q.pos
  simp only [atX,minus,read_add,read_scale]
  push_cast
  field_simp
  ring

@[simp] theorem at_times (x : ℝ) (p q : Q) : atX x (p*q) = atX x p * atX x q := by
  change atX x (times p q) = _
  simp only [atX,times,read_mul,Nat.cast_mul,div_mul_div_comm]
  ring

def check (p q : Q) :=
  same (scale q.den p.num) (scale p.den q.num)

theorem equal {p q : Q} (h : check p q = true) (x : ℝ) : atX x p = atX x q := by
  have he := same_read x _ _ h
  rw [read_scale,read_scale] at he
  push_cast at he
  unfold atX
  rw [div_eq_div_iff (by exact_mod_cast p.pos.ne') (by exact_mod_cast q.pos.ne')]
  linarith only [he]

def small (p : Q) (r : Z) (d : ℕ) (n k : ℕ) :=
  if h : 0 < d then check p (ofCheb r d h) && decide (norm r*k ≤ d*n) else false

theorem certified {p : Q} {r : Z} {d n k : ℕ} (h : small p r d n k = true)
    (hk : 0 < k) (hx : x ∈ Icc (-1) 1) : |atX x p| ≤ (n:ℝ)/k := by
  unfold small at h
  split at h
  next hd =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [equal h.1,at_cheb hx,abs_div,Nat.abs_cast,
      div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hk)]
    apply (mul_le_mul_of_nonneg_right (series_bound _ _ _) (Nat.cast_nonneg k)).trans
    rw [mul_comm (n:ℝ)]
    exact_mod_cast h.2
  contradiction

#print axioms certified
end AppendixE.Exact
