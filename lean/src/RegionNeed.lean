import Single

/-! A box has only four relevant location bands. On each band the
admissible spacing interval is fixed and the required passing price
is decreasing in the spacing. Thus two endpoints suffice even for a
box crossing several failure thresholds. -/

namespace Forest
open Grid

def shortReq : Nat := 668244975811715674

def tier (k cut p q : Nat) :=
  if k ≤ cut then p else if k = cut+1 then q else 108815960000000

def band (B : Box) (req lo hi left upper mark bound cut p q : Nat) :=
  let a := max B.x (960-B.b-hi)
  let b := min B.y (960-B.a-lo)
  Nat.blt b a ||
    (Nat.ble left a && Nat.ble b upper && Nat.ble mark bound &&
      Nat.ble (tier a cut p q) req)

def requirement (B : Box) (req : Nat) : Bool :=
  Nat.ble shortReq req || Nat.blt (B.b+B.y) 330 ||
    (band B req 0 480 123 137 (max B.u B.v) 24 126 668228815960000000 667708815960000000 &&
     band B req 481 575 123 143 B.u 24 126 668228815960000000 667708815960000000 &&
     band B req 576 600 123 143 B.u 25 123 667844815960000000 667508815960000000 &&
     band B req 601 630 117 150 B.u 27 123 667844815960000000 667508815960000000)

set_option maxHeartbeats 1200000

private theorem tier_anti {a b cut p q : Nat} (hab : a ≤ b)
    (hp : q ≤ p) (hq : 108815960000000 ≤ q) : tier b cut p q ≤ tier a cut p q := by
  unfold tier
  split_ifs <;> omega

private theorem band_ok {B : Box} {i j k n m req lo hi left upper mark bound cut p q : Nat}
    (h : band B req lo hi left upper mark bound cut p q = true)
    (hm : Has B i k n m) (he : i+j+k = 960) (hlo : lo ≤ j) (hhi : j ≤ hi)
    (hp : q ≤ p := by decide) (hq : 108815960000000 ≤ q := by decide) :
    left ≤ k ∧ k ≤ upper ∧ mark ≤ bound ∧ tier k cut p q ≤ req := by
  simp only [band, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  unfold Has at hm
  have hl : max B.x (960-B.b-hi) ≤ k := by omega
  have hu : k ≤ min B.y (960-B.a-lo) := by omega
  rcases h with h|⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  · omega
  · exact ⟨Nat.le_trans h₁ hl, Nat.le_trans hu h₂, h₃,
      Nat.le_trans (tier_anti hl hp hq) h₄⟩

private def price (i k m : Nat) :=
  if (if i ≤ 600 then 123 else 117) ≤ k ∧
      k ≤ (if i ≤ 480 then 137 else if i ≤ 600 then 143 else 150) ∧
      m ≤ (if i ≤ 575 then 24 else if i ≤ 600 then 25 else 27) then
    if i ≤ 575 then tier k 126 668228815960000000 667708815960000000
    else tier k 123 667844815960000000 667508815960000000
  else shortReq

private theorem price_le (i k m : Nat) : price i k m ≤ shortReq := by
  unfold price tier
  split_ifs <;> decide

private theorem need_formula {i j k n m : Nat} (he : i+j+k = 960) (hu : k < 160)
    (hm : m < 38) :
    Grid.need (point i n) (point j m) = if i ≤ 630 ∧ j ≤ 480 then (price i k m:Int) else 0 := by
  have hi : (point i n).1.val = i := Nat.mod_eq_of_lt (by omega : i < 961)
  have hj : (point j m).1.val = j := Nat.mod_eq_of_lt (by omega : j < 961)
  have hv : (point j m).2.val = m := Nat.mod_eq_of_lt hm
  have hs : sep (point i n) (point j m) = k := by rw [sep,hi,hj]; omega
  simp only [Grid.need, tested, passes, spacing, hi, hj, hv, hs, price,
    ite_eq_right (show ¬ 200 ≤ k by omega)]
  split
  · unfold tier
    split_ifs <;> decide
  · rfl

private theorem need_cut {i j k n m req : Nat} (he : i+j+k = 960)
    (hu : k < 160) (hm : m < 38)
    (ht : i ≤ 630 → j ≤ 480 → price i k m ≤ req) :
    Grid.need (point i n) (point j m) ≤ (req:Int) := by
  rw [need_formula he hu hm]
  split
  next h => exact Int.ofNat_le.mpr (ht h.1 h.2)
  next => exact Int.natCast_nonneg _

private theorem first_band {i k m req : Nat} (hi : i ≤ 480)
    (hb : 123 ≤ k ∧ k ≤ 137 ∧ m ≤ 24 ∧
      tier k 126 668228815960000000 667708815960000000 ≤ req) : price i k m ≤ req := by
  simp only [price, ite_eq_left hi, ite_eq_left (show i ≤ 600 by omega),
    ite_eq_left (show i ≤ 575 by omega), ite_eq_left (show 123 ≤ k ∧ k ≤ 137 ∧ m ≤ 24 by omega)]
  exact hb.2.2.2

theorem requirement_ok {B : Box} {req i k n m : Nat}
    (h : requirement B req = true) (ho : 2*i+k ≤ 960) (hmem : Has B i k n m)
    (hk : 72 ≤ k) (hu : k < 160) (hn : n < 38) (hm : m < 38) :
    Grid.need (point i n) (point (960-i-k) m) ≤ (req : Int) ∧
    Grid.need (point (960-i-k) m) (point i n) ≤ (req : Int) := by
  let j := 960-i-k
  have he : i+j+k = 960 := by unfold j; omega
  have he' : j+i+k = 960 := by omega
  have hi : i ≤ 480 := by omega
  have hlabels : n ≤ B.u ∧ m ≤ B.v := by unfold Has at hmem; omega
  refine ⟨need_cut he hu hm ?_, need_cut he' hu hn ?_⟩
  · intro _ hj
    simp only [requirement, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with (h|h)|⟨⟨⟨h₀,_⟩,_⟩,_⟩
    · exact Nat.le_trans (price_le i k m) h
    · unfold Has at hmem; omega
    · have hu₀ := band_ok h₀ hmem he (Nat.zero_le _) hj
      exact first_band hi (by omega)
  · intro hj _
    change price j k n ≤ req
    simp only [requirement, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with (h|h)|⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩
    · exact Nat.le_trans (price_le j k n) h
    · unfold Has at hmem; omega
    · by_cases hd : j ≤ 480
      · have hu₀ := band_ok h₀ hmem he (Nat.zero_le _) hd
        exact first_band hd (by omega)
      by_cases hv : j ≤ 575
      · have ht := band_ok h₁ hmem he (by omega) hv
        simp only [price, ite_eq_right hd, ite_eq_left hv, ite_eq_left (show j ≤ 600 by omega),
          ite_eq_left (show 123 ≤ k ∧ k ≤ 143 ∧ n ≤ 24 by omega)]
        exact ht.2.2.2
      by_cases hw : j ≤ 600
      · have ht := band_ok h₂ hmem he (by omega) hw
        simp only [price, ite_eq_right hd, ite_eq_right hv, ite_eq_left hw,
          ite_eq_left (show 123 ≤ k ∧ k ≤ 143 ∧ n ≤ 25 by omega)]
        exact ht.2.2.2
      · have ht := band_ok h₃ hmem he (by omega) hj
        simp only [price, ite_eq_right hd, ite_eq_right hv, ite_eq_right hw,
          ite_eq_left (show 117 ≤ k ∧ k ≤ 150 ∧ n ≤ 27 by omega)]
        exact ht.2.2.2

#print axioms requirement_ok
end Forest
