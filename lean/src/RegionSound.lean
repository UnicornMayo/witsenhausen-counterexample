import CornerSound
import RegionShape
import RegionNeed
import LeafEndpoint
import ProjectPair
import ProjectEndpoint

namespace Forest
open Packed Grid Project

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def discounted (i j k n m h : Nat) : Int :=
  localV i n h + localV j m h - level h * total +
    (SampleNat.credit k n m (weightV i n) (weightV j m) : Int)

/-- Combine a lower bound on the source term with the overlap penalty.
Both orientations of the failure tests are required. -/
theorem pair_of_bound (H : SiteFacts) (a b : V) (h : Nat) (req : Nat)
    (hk : 72 ≤ sep a b) (hu : sep a b < 160) (hh : h ≤ 27)
    (hb : h = 0 ↔ 18*((sep a b:Int)+1) > radius a.2.val + radius b.2.val + 200)
    (hd : need a b ≤ (req:Int) ∧ need b a ≤ (req:Int))
    (hz : max (max (demandV a.1.val a.2.val) (demandV b.1.val b.2.val)) (req:Int) ≤
      discounted a.1.val b.1.val (sep a b) a.2.val b.2.val h) :
    rowPair a b = true := by
  rw [rowPair_eq, comparePair]
  split
  · rw [decide_eq_true_eq,raw_eq H a b hk,Grid.raw,
        ite_eq_right (show ¬ 200 ≤ sep a b by omega),ite_eq_right (not_le.mpr hu),
        ← H.weights a,← H.weights b,← SampleNat.credit_eq _ _ _ _ hk hu,← add_assoc]
    have hs := localV_pair H a b h hk hu hh hb
    rw [pot_eq,pot_eq] at hs
    exact le_trans (max_le_max le_rfl (max_le hd.1 hd.2))
      (le_trans hz (add_le_add hs le_rfl))
  · rfl

theorem endpoints_bound {B : Box} {P : Plane} {i k n m h : Nat} {t : Terms}
    (hc : checkPlane B P = true) (he : sides B P h t = true) (mode : Mode P h t)
    (ho : 2*i+k ≤ 960) (hm : Has B i k n m)
    (hk : 72 ≤ k) (hu : k < 160)
    (hn : SampleNat.channel n = SampleNat.channel B.l)
    (hr : SampleNat.channel m = SampleNat.channel B.r) :
    max (max (demandV i n) (demandV (960-i-k) m)) (P.req:Int) ≤
      discounted i (960-i-k) k n m h := by
  obtain ⟨ha,hb,hx,hy,hl,ht,hl',ht'⟩ := hm
  have hj : B.c ≤ 960-i-k := by unfold Box.c; omega
  have hj' : 960-i-k ≤ B.d := by unfold Box.d; omega
  rw [sides,Bool.and_eq_true] at he
  obtain ⟨le,ri⟩ := he
  obtain ⟨hx0,hx1,h1,h2,h3⟩ := endpoint_ok le ha hb hl ht
  obtain ⟨hy0,hy1,g2,g1,g3⟩ := endpoint_ok ri hj hj' hl' ht'
  have hg := credit_bound hc mode hk hu hx hy hn hr hx0 hx1 hy0 hy1
  exact linear_bound P t i (960-i-k) k h _ _ _ _ _ _ _ (by omega)
    h1 h2 h3 g2 g1 g3 hg

theorem region_safe (H : SiteFacts) (B : Box) (P : Plane)
    (hs : shape B P = true) (hr : requirement B P.req = true)
    (he : endTest B P = true) (hc : checkPlane B P = true) : Safe Goal B := by
  intro i k n m ho hm
  obtain ⟨hk,hu,hn,hm',hh,hh',hl,hr',hd⟩ := shape_ok hs hm
  have hdemand := requirement_ok hr ho hm hk hu hn hm'
  rw [endTest,Bool.and_eq_true] at he
  obtain ⟨hhigh,hlow⟩ := he
  obtain ⟨h,t,hmode,hside,hcap,hact⟩ :
      ∃ (h : Nat) (t : Terms), Mode P h t ∧ sides B P h t = true ∧ h ≤ 27 ∧
        (h = 0 ↔ 18*((k:Int)+1) > radius n + radius m + 200) := by
    by_cases hy : 18*((k:Int)+1) > radius n + radius m + 200
    · have ha : 0 < P.low := Nat.pos_of_ne_zero (fun h => (not_le.mpr hy) (hd h))
      rw [ite_eq_left ha] at hlow
      exact ⟨0,terms (Low P.low),Or.inr ⟨ha,rfl,rfl⟩,hlow,by decide,iff_of_true rfl hy⟩
    · exact ⟨P.h,P.t,Or.inl ⟨rfl,rfl⟩,hhigh,hh',iff_of_false (Nat.ne_of_gt hh) hy⟩
  have hz := endpoints_bound hc hside hmode ho hm hk hu hl hr'
  have hi : i < 961 := by omega
  have hj : 960-i-k < 961 := by omega
  have hsep : sep (point i n) (point (960-i-k) m) = k := by
    simp only [sep,point,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
    omega
  apply pair_of_bound H _ _ h P.req (hsep.symm ▸ hk) (hsep.symm ▸ hu) hcap _ hdemand
  · rw [hsep]; simp only [point,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
      Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm']
    exact hz
  · rw [hsep]; simpa only [point,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
      Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm'] using hact

#print axioms region_safe
end Forest
