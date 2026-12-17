import EPackGrid

/-! Signed-frequency packing by Horner evaluation. Each row is traversed
for the positive and reflected powers. The same procedure then combines
the rows, now with the vertical radix B^W. Missing entries are zero. -/
namespace AppendixE.Pack
open Sign
set_option maxHeartbeats 1800000

def horner (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::s => a+B*horner B s

def reverseHorner (B : ℤ) (u : ℤ) : List ℤ → ℤ
  | [] => u
  | a::s => reverseHorner B (u*B+a) s

def mirror (B : ℤ) (m i : ℕ) (s : List ℤ) :=
  B^(m+i)*horner B s + B^(m+1-i-s.length)*reverseHorner B 0 s

def fastCode (B m n W : ℕ) (p : Grid) : ℤ :=
  mirror ((B:ℤ)^W) n 0 (p.map (mirror (B:ℤ) m 0))

theorem reverseHorner_eq (B u : ℤ) (s : List ℤ) :
    reverseHorner B u s = u*B^s.length + reverseHorner B 0 s := by
  induction s generalizing u with
  | nil => simp [reverseHorner]
  | cons a s ih =>
    simp only [reverseHorner,List.length_cons]
    rw [ih (u*B+a),ih (0*B+a),pow_succ]
    ring

@[simp] theorem mirror_nil (B : ℤ) (m i : ℕ) :
    mirror B m i [] = 0 := by simp [mirror,horner,reverseHorner]

theorem mirror_cons {m i : ℕ} {s : List ℤ} (B a : ℤ) (hi : i+(a::s).length ≤ m+1) :
    mirror B m i (a::s) = a*(B^(m+i)+B^(m-i)) + mirror B m (i+1) s := by
  rw [mirror,mirror,horner,reverseHorner,zero_mul,zero_add,reverseHorner_eq B a s]
  simp only [List.length_cons] at hi ⊢
  have h₁ : m+1-i-(s.length+1)=m+1-(i+1)-s.length := by omega
  have h₂ : m-i = m+1-(i+1)-s.length + s.length := by omega
  rw [h₁,h₂,pow_add _ _ s.length,←Nat.add_assoc m i 1,pow_succ]
  ring

theorem mode_factor (B m n W i j : ℕ) (a : ℤ) :
    mode B m n W i j a =
      a*((B:ℤ)^(m+i)+(B:ℤ)^(m-i))*(((B:ℤ)^W)^(n+j)+((B:ℤ)^W)^(n-j)) := by
  simp only [mode,idx,pow_add (B:ℤ),pow_mul]
  ring

theorem row_factor {m i : ℕ} (B n W j : ℕ) (s : Z) (hi : i+s.length ≤ m+1) :
    row B m n W i j s =
      mirror (B:ℤ) m i s*(((B:ℤ)^W)^(n+j)+((B:ℤ)^W)^(n-j)) := by
  induction s generalizing i with
  | nil => simp [row]
  | cons a s ih =>
    rw [row,mode_factor,mirror_cons _ _ hi,add_mul]
    have hs : i+1+s.length ≤ m+1 := by simp only [List.length_cons] at hi;omega
    rw [ih hs]

theorem code_factor {m n j : ℕ} (B W : ℕ) (p : Grid)
    (hi : ∀ s ∈ p, s.length ≤ m+1) (hj : j+p.length ≤ n+1) :
    code B m n W j p = mirror ((B:ℤ)^W) n j (p.map (mirror (B:ℤ) m 0)) := by
  induction p generalizing j with
  | nil => simp [code]
  | cons s p ih =>
    obtain ⟨hs,hp⟩ := List.forall_mem_cons.mp hi
    simp only [List.length_cons] at hj
    rw [code,List.map_cons,mirror_cons _ _ (by simp only [List.length_cons,List.length_map];omega),
      row_factor B n W j s (by omega),ih hp (by omega)]

theorem fastCode_eq {B m n W : ℕ} {p : Grid} (hp : box m n p) :
    fastCode B m n W p = code B m n W 0 p :=
  (code_factor B W p hp.2 (by simpa using hp.1)).symm

#print axioms fastCode_eq
end AppendixE.Pack
