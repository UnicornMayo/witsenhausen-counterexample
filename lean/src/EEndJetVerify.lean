import EEndJetWindow

/-! A successful numerical comparison on one closed interval implies
all six real inequalities on the whole interval. -/
noncomputable section
namespace AppendixE.End.Table.Test
open Set Jet AppendixE.End.Ref.Mid
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def Covers (a b : ℤ) : Prop :=
  ∀ x : ℝ, (a:ℝ) ≤ 1000000*x → 1000000*x ≤ (b:ℝ) → Tests x

theorem contiguous {a b c : ℤ} (h : Covers a b) (k : Covers b c) : Covers a c := by
  intro x hx hy
  rcases _root_.le_total (1000000*x) (b:ℝ) with hl|hl
  · exact h x hx hl
  exact k x hl hy

theorem local_test {a b : ℤ} {g : Chart} (hc : passes a b g = true)
    {t x : ℝ} (ht : |t| ≤ 1) (hz : (zone a b).Good t x) : Tests x := by
  unfold passes at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := hc
  have hy := hz.next ht g.y
  have hu := hy.next ht g.u
  have ha := hu.next ht g.a
  have hb := hz.neg.next ht g.b
  have hL := ratioR_ok ht hz hy g.l
  have hr := ratioL_ok ht hz hb g.r
  exact ⟨(aX_ok ht hz hy hL).check ht (n0p022_ok t) h₁,
    (bX_ok ht hz hy hL).check ht (n0p030_ok t) h₂,
    (uX_ok ht hz).check ht (n0p004_ok t) h₃,
    (debitX_ok ht hz).neg.check ht (downX_ok ht hz hb hr) h₄,
    (upX_ok ht hz hb hr).check ht (debitX_ok ht hz) h₅,
    (targetX_ok ht hz).check ht (netX_ok ht hz hy hu ha hL) h₆⟩

theorem cell {a b : ℤ} {g : Chart} (hab : a < b) (hc : passes a b g=true) : Covers a b := by
  intro x hx hy
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  let t := (2000000*x-a-b)/((b:ℝ)-a)
  have ht : |t| ≤ 1 := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩
  have he : ((a:ℝ)+b)/2000000+((b:ℝ)-a)/2000000*t=x := by
    unfold t
    field_simp
    ring
  have hh := zone_sound a b t
  rw [he] at hh
  exact local_test hc ht hh

#print axioms cell
end AppendixE.End.Table.Test
