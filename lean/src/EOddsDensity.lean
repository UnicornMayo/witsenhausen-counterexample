import EOddsWidths

/-! The physical endpoint quotients. Reversing the normalizing
endpoint proves monotonicity in the outer cut without differentiating
a Mills ratio. -/
noncomputable section
namespace AppendixE.Odds
open Real Set AppendixD.Force
set_option maxHeartbeats 2100000

def Rp (c : Cuts) := γ (c 0) * exp (-logRatio c/2) / leftMass c
def Rq (c : Cuts) := γ (c 1) * (1/leftMass c+1/rightMass c)
def Rs (c : Cuts) := γ (c 2) * exp (logRatio c/2) / rightMass c

def shared (x i j : ℝ) := 1/I (-x) i + 1/I x j
def outer (x i v : ℝ) := I x v / (I (x-i) i ^2 * I (-x) i)

structure Density (c : Cuts) (P Q S : ℝ) : Prop where
  first : Rp c ≤ P
  middle : Rq c ≤ Q
  last : Rs c ≤ S

variable {x w z i j u v P Q S : ℝ} {c : Cuts}

theorem outer_eq (x v : ℝ) (hi : 0 < i) :
    outer x i v = exp ((2*x*i-i^2)/25) * I x v / I (-x) i ^3 := by
  have he : I (-x) i = E (-x) i * I (x-i) i := by
    rw [backward,I,sub_add_cancel]
    have hγ : γ (x-i) = γ x * E (-x) i := by
      rw [←reflected (x-i),show -(x-i) = -x+i by ring,E_ratio,reflected]
    rw [hγ]
    have hp : 0 < E (-x) i := exp_pos _
    have hg : 0 < γ x := gamma_pos _
    field_simp
  have hf : exp ((2*x*i-i^2)/25) = E (-x) i ^2 := by
    rw [sq (E (-x) i),E,←exp_add]; congr 1; ring
  unfold outer
  rw [he,hf]
  have hp : 0 < E (-x) i := exp_pos _
  have hv := I_pos hi (x-i)
  field_simp

theorem outer_mono (hi : 0 < i) (hi' : i ≤ w) (hz : 0 < z) (hv : z ≤ v) (x : ℝ) :
    outer x w z ≤ outer x i v := by
  have hh := I_pos hi (x-i)
  have hu := I_pos hi (-x)
  have hc : I (x-i) i ≤ I (x-w) w :=
    (I_anti hi.le (by linarith : x-w ≤ x-i)).trans (I_mono _ hi')
  exact div_le_div₀ (I_pos (hz.trans_le hv) _).le (I_mono x hv)
    (mul_pos (pow_pos hh _) hu)
    (mul_le_mul (pow_le_pow_left₀ hh.le hc _) (I_mono _ hi') hu.le (sq_nonneg _))

namespace Widths
variable (hw : Widths c i j u v)
include hw

theorem left_pos : 0 < leftMass c := by
  rw [leftMass_eq]
  exact mul_pos (gamma_pos _) (I_pos (hw.pos.trans_le hw.one.1) _)

theorem right_pos : 0 < rightMass c := by
  rw [rightMass_eq]
  exact mul_pos (gamma_pos _) (I_pos (hw.pos'.trans_le hw.two.1) _)

theorem shared_bound : Rq c ≤ shared (c 1) i j := by
  have h := gamma_pos (c 1)
  have he (x : ℝ) : γ (c 1)*(1/(γ (c 1)*x))=1/x := by unfold γ; field_simp
  rw [Rq,leftMass_eq,rightMass_eq,mul_add,he,he,shared]
  exact add_le_add (one_div_le_one_div_of_le (I_pos hw.pos _) (I_mono _ hw.one.1))
    (one_div_le_one_div_of_le (I_pos hw.pos' _) (I_mono _ hw.two.1))

theorem first_bound : Rp c ^2 ≤ outer (c 1) i v := by
  have hm := hw.left_pos
  have hn := hw.right_pos
  have hl : exp (-logRatio c/2)^2 = rightMass c / leftMass c := by
    rw [sq,←exp_add,show -logRatio c/2+-logRatio c/2 = -logRatio c by ring,exp_neg]
    change (exp (log (leftMass c/rightMass c)))⁻¹ = _
    rw [exp_log (div_pos hm hn),inv_div]
  have he : leftMass c = γ (c 0)*I (c 0) (c 1-c 0) := by
    rw [I,add_sub_cancel,mul_div_cancel₀ _ (gamma_pos _).ne']; rfl
  apply le_trans _ (outer_mono hw.pos hw.one.1 (hw.pos'.trans_le hw.two.1) hw.two.2 _)
  rw [Rp,div_pow,mul_pow,hl,outer,sub_sub_cancel,
    show I (c 0) (c 1-c 0) = leftMass c / γ (c 0) by
      rw [he,mul_div_cancel_left₀ _ (gamma_pos _).ne'],
    show I (-(c 1)) (c 1-c 0) = leftMass c / γ (c 1) by
      rw [leftMass_eq,mul_div_cancel_left₀ _ (gamma_pos _).ne'],
    show I (c 1) (c 2-c 1) = rightMass c / γ (c 1) by
      rw [rightMass_eq,mul_div_cancel_left₀ _ (gamma_pos _).ne']]
  have hp := gamma_pos (c 0)
  have hq := gamma_pos (c 1)
  exact le_of_eq (by unfold γ; field_simp)

theorem last_bound : Rs c ^2 ≤ outer (-(c 1)) j u := by
  have hm := hw.left_pos
  have hn := hw.right_pos
  have hl : exp (logRatio c/2)^2 = leftMass c / rightMass c := by
    rw [sq,←exp_add,show logRatio c/2+logRatio c/2 = logRatio c by ring]
    exact exp_log (div_pos hm hn)
  apply le_trans _ (outer_mono hw.pos' hw.two.1 (hw.pos.trans_le hw.one.1) hw.one.2 _)
  rw [Rs,div_pow,mul_pow,hl,outer,neg_neg,
    show -(c 1)-(c 2-c 1) = -(c 2) by ring,
    show I (-(c 2)) (c 2-c 1) = rightMass c / γ (c 2) by
      rw [backward,sub_sub_cancel]; rfl,
    show I (-(c 1)) (c 1-c 0) = leftMass c / γ (c 1) by
      rw [leftMass_eq,mul_div_cancel_left₀ _ (gamma_pos _).ne'],
    show I (c 1) (c 2-c 1) = rightMass c / γ (c 1) by
      rw [rightMass_eq,mul_div_cancel_left₀ _ (gamma_pos _).ne']]
  have hp := gamma_pos (c 2)
  have hq := gamma_pos (c 1)
  exact le_of_eq (by unfold γ; field_simp)

theorem certify (hp : 0 ≤ P) (hs : 0 ≤ S)
    (ha : outer (c 1) i v ≤ P^2) (hb : shared (c 1) i j ≤ Q)
    (hc : outer (-(c 1)) j u ≤ S^2) :
    Density c P Q S :=
  ⟨le_of_sq_le_sq (hw.first_bound.trans ha) hp,hw.shared_bound.trans hb,
    le_of_sq_le_sq (hw.last_bound.trans hc) hs⟩

end Widths
#print axioms Widths.certify
end AppendixE.Odds
