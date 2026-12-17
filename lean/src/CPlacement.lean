import BContinuous
import CBridgeGeneral

/-! Identify the active term of the simplified rule from Appendix B.
The half-open convention in B implies the closed mesh convention in C. -/
noncomputable section
namespace GridTransfer
open WitsExt Finset
set_option maxHeartbeats 1500000
variable {Ω : Type*} [Fintype Ω] {η ν₀ a : ℝ} {n : ℕ}
variable {B : Book Ω (Fin (n+1)) (Fin n) η ν₀}
variable (P : Path B a)
def Path.positions := univ.image P.z

lemma Path.mem_positions (i) : P.z i ∈ P.positions :=
  mem_image_of_mem _ (mem_univ i)

variable {P} {l : Fin (n+1) → ℝ → ℝ} {x y z : ℝ}
lemma incident_of_mem {i} (h : Gap.Incident P.positions x (P.z i)) :
    Incident P.z x i := by
  rcases h.2 with ⟨hi,h⟩|⟨hi,h⟩
  · exact ⟨fun _ hj => hj.le.trans hi,fun j hj =>
      le_of_not_gt fun he => hj.not_ge (h _ (P.mem_positions j) he.le)⟩
  exact ⟨fun j hj => le_of_not_gt fun he => hj.not_ge (h _ (P.mem_positions j) he),
    fun _ hj => hi.le.trans hj.le⟩

lemma Matched.consecutive (m : Matched P l)
    (hy : Gap.Incident P.positions x y) (hz : Gap.Incident P.positions x z)
    (hx : y ≤ x) (hx' : x < z) :
    ∃ e, P.z (B.start e) = y ∧ P.z (B.stop e) = z := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy.1
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz.1
  have hij : i < j := m.ordered.lt_iff_lt.mp (hx.trans_lt hx')
  let e : Fin n := ⟨i.val,by omega⟩
  have he : e.castSucc = i := Fin.ext rfl
  have he' : e.succ = j := by
    have hes : e.succ.val = i.val+1 := rfl
    suffices hh : ¬ e.succ < j by omega
    intro h
    have hh : P.z i < P.z e.succ := m.ordered (he ▸ Fin.castSucc_lt_succ)
    rcases le_or_gt (P.z e.succ) x with hv|hv
    · rcases hy.2 with h₁|h₁
      · exact hh.not_ge (h₁.2 _ (P.mem_positions _) hv)
      · exact h₁.1.not_ge hx
    rcases hz.2 with h₂|h₂
    · exact hx'.not_ge h₂.1
    · exact (m.ordered h).not_ge (h₂.2 _ (P.mem_positions _) hv)
  exact ⟨e,by rw [m.first,he],by rw [m.second,he']⟩

lemma project_interval {u v c H : ℝ} (huv : u < v)
    (hc : c ≤ H) (hl : c+a*(max (u-x) 0)^2 ≤ H)
    (hr : c+a*(max (x-v) 0)^2 ≤ H) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ c+a*((1-t)*u+t*v-x)^2 ≤ H := by
  rcases le_or_gt x u with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)] at hl
    exact ⟨0,by norm_num,by simpa using hl⟩
  rcases le_or_gt v x with h'|h'
  · rw [max_eq_left (sub_nonneg.mpr h')] at hr
    refine ⟨1,by norm_num,?_⟩
    simp only [sub_self,zero_mul,one_mul,zero_add]
    rwa [show (v-x)^2=(x-v)^2 by ring]
  have hd := sub_pos.mpr huv
  refine ⟨(x-u)/(v-u),⟨div_nonneg (sub_nonneg.mpr h.le) hd.le,
    (div_le_one hd).mpr (by linarith only [h'])⟩,?_⟩
  rw [show (1-(x-u)/(v-u))*u+(x-u)/(v-u)*v-x=0 by field_simp; ring]
  simpa using hc

open AppendixA (risk)
variable {g R : ℝ → ℝ} {s d₀ L : ℝ}

/-- Between the incident sites, the competing point is the projection
onto the interval of allowed positions. With one site only one wall is used. -/
theorem Matched.active (m : Matched P l)
    (h : Gap.Between g P.positions R P.c d₀ L x s) (hg : AppendixA.Estimator g)
    (ha : 0 < a) (hη : 0 < η) (hL : 0 < L)
    (hs : 4*a*(P.cap-P.c) ≤ L^2)
    (he : P.gap = (2*P.c-P.cap)/L) (hr : ∀ i, P.R i = R (P.z i))
    (hc : a*(s-x)^2 + risk g s < P.cap) :
    P.Active x (a*(s-x)^2 + risk g s) := by
  have hp := mul_nonneg ha.le (sq_nonneg (s-x))
  have hc' : risk g s < P.cap := (le_add_of_nonneg_left hp).trans_lt hc
  have low := h.high.le.trans (le_add_of_nonneg_left hp)
  by_cases hleft : ∃ y ∈ P.positions, y ≤ x
  · obtain ⟨u,hu,hx⟩ := hleft
    obtain ⟨y,hy,_,hy'⟩ := Gap.left_neighbor hu hx
    have h₁ := (h.walls hg ha hL hs hc hy).1 hy'
    by_cases hright : ∃ z ∈ P.positions, x < z
    · obtain ⟨v,hv,hx'⟩ := hright
      obtain ⟨z,hz,hz',_⟩ := Gap.right_neighbor hv hx'
      have h₂ := (h.walls hg ha hL hs hc hz).2 hz'
      have hw := h.open_gap hL hc' hy hz hy' hz'
      rw [← he] at hw
      obtain ⟨e,hl',hr'⟩ := m.consecutive hy hz hy' hz'
      obtain ⟨t,ht,hcost⟩ := project_interval (by linarith only [hη,P.hgap,hw]) low h₁ h₂
      refine .gap e t ht (hl'.trans_le hy') (hz'.le.trans_eq hr'.symm) ?_ ?_
      · rwa [P.spacing,hr,hr,hl',hr']
      rwa [hr,hr,hl',hr',← sub_eq_add_neg z]
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy.1
    refine .ray i (x+max (P.z i+R (P.z i)-x) 0) 1 (.inl rfl) ?_ ?_ ?_ ?_
    · intro j
      have hj : P.z j ≤ x := le_of_not_gt fun h' => hright ⟨_,P.mem_positions j,h'⟩
      rcases hy.2 with h'|h'
      · rw [one_mul]; exact sub_nonneg.mpr (h'.2 _ (P.mem_positions j) hj)
      exact False.elim (h'.1.not_ge hy')
    · rw [one_mul]; exact sub_nonneg.mpr hy'
    · rw [hr,one_mul]
      linarith only [le_max_left (P.z i+R (P.z i)-x) 0]
    · rwa [add_sub_cancel_left]
  have allright (j) : x < P.z j := lt_of_not_ge fun h' => hleft ⟨_,P.mem_positions j,h'⟩
  obtain ⟨z,hz,hz',_⟩ := Gap.right_neighbor (P.mem_positions 0) (allright 0)
  have h₂ := (h.walls hg ha hL hs hc hz).2 hz'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz.1
  refine .ray i (x-max (x-(P.z i-R (P.z i))) 0) (-1) (.inr rfl) ?_ ?_ ?_ ?_
  · intro j
    rcases hz.2 with h'|h'
    · exact False.elim (hz'.not_ge h'.1)
    linarith only [h'.2 _ (P.mem_positions j) (allright j)]
  · linarith only [hz']
  · rw [hr]; linarith only [le_max_left (x-(P.z i-R (P.z i))) 0]
  · rwa [sub_right_comm,sub_self,zero_sub,neg_sq]
end GridTransfer
