import ProjectBounds
import ProjectLocal

namespace Project
open Packed PackedNat
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

def BoundedBank : Prop :=
  ∀ {i n h : Nat}, i < 961 → n < 38 → h ≤ 27 → lane 64 (cache i h) n < 3*2^60

private theorem signed {L q D v A : Int} {i V d w : Nat}
    (hA : 0 ≤ A)
    (hl : v = (V:Int) - 1152921504606846976)
    (hd : (d:Int) = D) (h : d + intercept L q i ≤ V + A.toNat*w) :
    L ≤ v + A*w - D + q*i := by
  have h₁ := Int.ofNat_le.mpr h
  rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg hA] at h₁
  unfold intercept at h₁
  omega

private theorem plain {L q v A : Int} {i V w : Nat}
    (hA : 0 ≤ A)
    (hl : v = (V:Int) - 1152921504606846976)
    (h : intercept L q i ≤ V + A.toNat*w) :
    L ≤ v + A*w + q*i := by
  have hs := signed (L:=L) (q:=q) (i:=i) (w:=w) hA hl (show ((0:Nat):Int) = 0 from rfl)
    (by rw [Nat.zero_add]; exact h)
  rwa [sub_zero] at hs

theorem endpoint_of (hcache : BoundedBank)
    {a b n0 n1 h x0 x1 : Nat} {α q1 q2 q3 L1 L2 L3 : Int}
    (hc : endpoint a b n0 n1 h x0 x1 α q1 q2 q3 L1 L2 L3 = true)
    {i n : Nat} (ha : a ≤ i) (hb : i ≤ b) (hl : n0 ≤ n) (hr : n ≤ n1) :
    x0 ≤ weightV i n ∧ weightV i n ≤ x1 ∧
    L1 ≤ localV i n h + α*weightV i n + q1*i ∧
    L2 ≤ localV i n h + α*weightV i n - demandV i n + q2*i ∧
    L3 ≤ localV i n h + α*weightV i n + q3*i := by
  simp only [endpoint,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hb',hn'⟩,hh⟩,hx⟩,hy⟩,hα⟩,hα'⟩,hrun⟩ := hc
  have hi : i < 961 := by omega
  have hn : n < 38 := by omega
  have step := LongGrid.scan_ok.mp hrun (i-a) (by omega)
  rw [Nat.add_sub_of_le ha] at step
  simp only [rowCheck,Bool.and_eq_true,Nat.ble_eq] at step
  obtain ⟨⟨hu,hv⟩,hm⟩ := step
  have hw (k) (hk : k < 38) : lane 64 (weights i) k < 2^30 :=
    (site_ok hi hk).2.2.1
  have hd (k) (hk : k < 38) : lane 64 (demands i) k < 2^60 :=
    (site_ok hi hk).2.2.2
  have hz (k) (hk : k < 38) : lane 64 (cache i h) k < 3*2^60 :=
    hcache hi hk hh
  obtain ⟨ha',hb'',nz,hv',hd'⟩ := rowMask_ok hn hl hr hw hd hz hα'
    (Nat.lt_add_one_of_le hx) (Nat.lt_add_one_of_le hy)
    (Nat.lt_add_one_of_le hu) (Nat.lt_add_one_of_le hv) hm
  have hwe : lane 64 (weights i) n = weightV i n := (site_ok hi hn).1
  have hde : (lane 64 (demands i) n:Int) = demandV i n := (site_ok hi hn).2.1
  rw [hwe] at ha' hb'' hv' hd'
  have he := localV_known nz
  have hc₁ := (max_le_iff.mp hv').1
  have hc₃ := (max_le_iff.mp hv').2
  exact ⟨ha',hb'',plain hα he hc₁,signed hα he hde hd',plain hα he hc₃⟩

#print axioms endpoint_of
end Project
