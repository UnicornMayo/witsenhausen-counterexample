import EOddsRank

/-! Local representations in mass coordinates imply the exact
directional switch inequality used in the reference-cut comparison. -/
noncomputable section
namespace AppendixE.Odds
open Real Set Filter Topology AppendixA AppendixD.Force
set_option maxHeartbeats 2600000

variable {e : Edge} {c a b g δ : Cuts} {J : Cuts → ℝ} {t : ℝ}

theorem twice (e : Edge) (hc : e.Box c) (δ : Cuts) (F H : Rank.Primitive) :
    ∃ l r, Rank.Two (along e c δ F H) 0 l r := by
  let a := G (c 0)
  let b := G (c 1)
  let s := G (c 2)
  have hm : 0 < b-a := sub_pos.mpr (stateLaw.strict hc.ordered.1)
  have hn : 0 < s-b := sub_pos.mpr (stateLaw.strict hc.ordered.2)
  have hr := Rank.ratio_two hm hn (δ 1-δ 0) (δ 2-δ 1)
  have ha := Rank.varying F (Rank.affine a (δ 0) 0) (Rank.affine b (δ 1) 0) hr
  have hb := Rank.varying H (Rank.affine b (δ 1) 0) (Rank.affine s (δ 2) 0) hr.neg
  have h₀ := Rank.Two.scale (e.d^2) (Rank.Overlap.derivative phi_law (shifted_law e.d)
    hm hn (δ 1-δ 0) (δ 2-δ 1))
  exact ⟨_,_,(h₀.add ha).add hb⟩

def atLine (J : Cuts → ℝ) (c δ : Cuts) (u : ℝ) :=
  J (fun i => G (c i)+δ i*u)

def Piece (e : Edge) (J : Cuts → ℝ) (c δ : Cuts) :=
  ∃ (F H : Rank.Primitive) (B : Cuts) (R : ℝ → ℝ) (k : ℝ),
    Data e c B F H ∧ Rank.Two R 0 k (∑ i, B i*δ i^2) ∧
    atLine J c δ =ᶠ[𝓝 0] fun u => along e c δ F H u + R u

theorem lower_line (he : Physical e) (hc : e.Box c) (hp : Piece e J c δ) :
    ∃ d, HasDerivAt (deriv (atLine J c δ)) d 0 ∧
      (∑ i, Λ i*δ i^2/γ (c i)) ≤ d := by
  obtain ⟨F,H,B,R,k,ht,hr,hh⟩ := hp
  obtain ⟨l,r,ha⟩ := twice e hc δ F H
  refine ⟨_,(ha.add hr).second.congr_of_eventuallyEq hh.deriv,?_⟩
  have hu := hessian he hc ht δ
  rw [ha.second.deriv] at hu
  apply le_trans _ hu
  apply Finset.sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (ht.positive i).le))
    (sq_nonneg _)) (gamma_pos _).le

def cut (a b : Cuts) (t : ℝ) : Cuts := fun i => End.cut G (a i) (b i) t
def velocity (a b : Cuts) : Cuts := fun i => G (b i)-G (a i)

theorem box (ha : e.Box a) (hb : e.Box b) (ht : t ∈ Icc (0:ℝ) 1) :
    e.Box (cut a b t) := by
  intro i
  have hi := (stateLaw.has_mass (End.coord_between G (a i) (b i) ht)).2
  rw [uIcc] at hi
  exact ⟨(le_min (ha i).1 (hb i).1).trans hi.1,hi.2.trans (max_le (ha i).2 (hb i).2)⟩

theorem shift (J : Cuts → ℝ) (a b : Cuts) (ht : t ∈ Icc (0:ℝ) 1) :
    atLine J (cut a b t) (velocity a b) = fun s => End.path G J a b (t+s) := by
  ext s
  unfold atLine End.path
  congr 1
  ext i
  have hi : G (cut a b t i) = End.coord G (a i) (b i) t :=
    (stateLaw.has_mass (End.coord_between G (a i) (b i) ht)).1
  rw [hi,velocity,End.coord,End.coord]
  ring

private theorem transfer {f j : ℝ → ℝ} {d : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (j x) x)
    (hd : HasDerivAt (deriv (fun x => f (t+x))) d 0) : HasDerivAt j d t := by
  have he : (fun x => j (t+x)) =ᶠ[𝓝 0] deriv (fun x => f (t+x)) := by
    have h₀ : ∀ᶠ x in 𝓝 (0:ℝ), t+x ∈ Ioo (0:ℝ) 1 :=
      ((continuousAt_id.const_add t).tendsto.eventually (Ioo_mem_nhds
        (by simpa using ht.1) (by simpa using ht.2)))
    filter_upwards [h₀] with x hx
    have hy := ((h _ (Ioo_subset_Icc_self hx)).comp x ((hasDerivAt_id' x).const_add t)).deriv
    simpa only [mul_one,Function.comp_def] using hy.symm
  have h₁ := hd.congr_of_eventuallyEq he
  rw [show (0:ℝ) = t-t by ring] at h₁
  have h₂ := h₁.comp (h:=fun x => x-t) t ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,add_sub_cancel,mul_one] using h₂

structure Path (e : Edge) (J : Cuts → ℝ) (a b g : Cuts) : Prop where
  first : ∃ (j : ℝ → ℝ) (s : Finset ℝ),
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (End.path G J a b) (j t) t) ∧
    ContinuousOn j (Icc 0 1) ∧ j 0 = ∑ i, g i*(G (b i)-G (a i)) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, t ∉ s → Piece e J (cut a b t) (velocity a b)

theorem directional (he : Physical e) (ha : e.Box a) (hb : e.Box b)
    (hp : Path e J a b g) :
    End.Directional G γ J a b g Λ := by
  obtain ⟨j,s,hd,hc,h₀,hi⟩ := hp.first
  refine ⟨j,s,hd,hc,h₀,?_⟩
  intro t ht hs
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨d,h₁,h₂⟩ := lower_line he (box ha hb ht') (hi t ht hs)
  rw [shift _ _ _ ht'] at h₁
  exact ⟨d,transfer ht hd h₁,h₂⟩

theorem pair_check (he : Physical e) (p : Pair) (f : Face)
    (ha : e.Box (p.reference f)) (hd : Denoms (p.reference f) (p.gradient f))
    (hp : Path e (p.objective f) (p.reference f) e.actual (p.gradient f))
    (hc : f.Enclosed e ((p.objective f (G ∘ p.reference f) -
      e.bill (p.reference f) (p.gradient f))/e.density)) :
    p.Check e f :=
  ⟨ha,hd,directional he ha he.box hp,he.1.comparison hc⟩

#print axioms pair_check
end AppendixE.Odds
