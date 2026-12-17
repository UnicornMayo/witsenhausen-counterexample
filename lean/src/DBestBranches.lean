import DJunction

/-! Central branches for any pointwise best response to a fixed estimator.
The estimator may be fitted to a different sender. The hypotheses below
concern the risk centers and do not require global optimality. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set Topology Filter
set_option maxHeartbeats 1500000
variable {S g : ℝ → ℝ} {l m n r L U V a b s t x : ℝ}

private theorem best_portion (hg : Estimator g) (hS : ∀ x, Minimum g x (S x))
    (hc : Accurate g m) (hm : m ∈ Icc L U)
    (hs : ∀ x ∈ Icc L U, Short g m x (branch g m x))
    (hr : ∀ x ∈ Icc L U, risk g (branch g m x) < 0.27) : Portion S g m L U := by
  have ha := analytic_of_estimator hg
  exact ⟨hc.fixed hg (hS m),hm,
    fun _ ha _ hb hh => action_order hg (hs _ ha).best (hs _ hb).best hh,
    fun _ hx => ((hs _ hx).smooth hg ha).1,
    fun x hx => by
      obtain ⟨_,hd,hp,hb⟩ := (hs _ hx).smooth hg ha
      exact ⟨hd,hp,hb (hr x hx)⟩,fun x hx => ⟨hs x hx,hr x hx⟩⟩

theorem CentralTie.junction_of_best (h : CentralTie g m n U s t)
    (hS : ∀ x, Minimum g x (S x)) (hc : Consecutive g m n) : Junction S g m n U := by
  have hg := h.pair.est
  have hl (x : ℝ) (hx : x ∈ Ico m U) := h.before hx (hS x)
  have hr (x : ℝ) (hx : x ∈ Ioc U n) := h.after hx (hS x)
  have ha (x : ℝ) (hx : x ∈ Icc m U) : Short g m x (branch g m x) := by
    rcases hx.2.eq_or_lt with rfl|he
    · rw [h.left.value hg]; exact h.left
    rw [(hl x ⟨hx.1,he⟩).value hg]
    exact hl x ⟨hx.1,he⟩
  have hb (x : ℝ) (hx : x ∈ Icc U n) : Short g n x (branch g n x) := by
    rcases hx.1.eq_or_lt with rfl|he
    · rw [h.right.value hg]; exact h.right
    rw [(hr x ⟨he,hx.2⟩).value hg]
    exact hr x ⟨he,hx.2⟩
  obtain ⟨h₁,h₂⟩ := h.limits hS
  refine ⟨hc,best_portion hg hS h.pair.left ⟨le_rfl,h.inside.1.le⟩ ha (fun x hx =>
    h.sharp ⟨hx.1,hx.2.trans h.inside.2.le⟩ (ha x hx).best),
    best_portion hg hS h.pair.right ⟨h.inside.2.le,le_rfl⟩ hb (fun x hx =>
      h.sharp ⟨h.inside.1.le.trans hx.1,hx.2⟩ (hb x hx).best),
    fun x hx => ((hl x hx).value hg).symm,fun x hx => ((hr x hx).value hg).symm,?_,
    s,t,h,fun _ => h.exact_two,h₁,h₂,h.jump_all,h.jump_flank⟩
  exact fun x hx hne => ⟨S x,hS x,fun _ hv => h.unique_off hx hne hv (hS x)⟩

/-- One or two successive switches between the two displayed centers.
Both extreme switch positions are recorded, coinciding for one switch.
Each Junction contains the analytic branches up to the limits, the exact
set of minimizing actions and the strict jump bound 5.03. -/
inductive CentralRun (S g : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℕ → Prop where
  | one {m n U : ℝ} (first : Junction S g m n U) : CentralRun S g m n U U 1
  | two {m n r U V : ℝ} (first : Junction S g m n U) (inner : |n| ≤ 7.50)
      (last : Junction S g n r V) : CentralRun S g m r U V 2

def LargeJump (S g : ℝ → ℝ) (q : ℝ) :=
  ∃ s t, (∀ u, Minimum g q u ↔ u = s ∨ u = t) ∧
    Tendsto S (𝓝[<] q) (𝓝 s) ∧ Tendsto S (𝓝[>] q) (𝓝 t) ∧ 5.43 < t-s

theorem Junction.large (h : Junction S g m n U) (hm : m ≤ 4.75) (hn : -4.75 ≤ n) :
    LargeJump S g U := by
  obtain ⟨s,t,_,ha,hb,hc,_,hd⟩ := h.limits
  exact ⟨s,t,ha,hb,hc,hd hm hn⟩

theorem Junction.unmirror (h : Junction (reflect S) (reflect g) m n U)
    (hg : Estimator g) (hS : ∀ x, Minimum g x (S x)) : Junction S g (-n) (-m) (-U) := by
  obtain ⟨_,_,ht,_⟩ := h.limits
  have ht' := ht.mirror
  rw [reflect_twice] at ht'
  exact ht'.junction_of_best hS (unmirror_pair hg h.adjacent)

theorem CentralRun.unmirror {k : ℕ} (h : CentralRun (reflect S) (reflect g) m n U V k)
    (hg : Estimator g) (hS : ∀ x, Minimum g x (S x)) :
    CentralRun S g (-n) (-m) (-V) (-U) k := by
  cases h with
  | one h => exact .one (h.unmirror hg hS)
  | two h₁ hi h₂ => exact .two (h₂.unmirror hg hS) (by rwa [abs_neg]) (h₁.unmirror hg hS)

theorem CentralRun.inside {k : ℕ} (h : CentralRun S g m n U V k) :
    m < U ∧ U ≤ V ∧ V < n := by
  cases h with
  | one h =>
    obtain ⟨_,_,ht,_⟩ := h.limits
    exact ⟨ht.inside.1,le_rfl,ht.inside.2⟩
  | two h₁ _ h₂ =>
    obtain ⟨_,_,ht,_⟩ := h₁.limits
    obtain ⟨_,_,hv,_⟩ := h₂.limits
    exact ⟨ht.inside.1,(ht.inside.2.trans hv.inside.1).le,hv.inside.2⟩

private theorem consecutive_middle (hl : Consecutive g m n) (hr : Consecutive g n r)
    (hc : Center g x) (hx : x ∈ Ioo m r) : x = n := by
  rcases lt_trichotomy x n with h|h|h
  · exact (hl.empty x ⟨hx.1,h⟩ hc).elim
  · exact h
  exact (hr.empty x ⟨h,hx.2⟩ hc).elim

theorem CentralRun.central {k : ℕ} (h : CentralRun S g m n U V k)
    (hc : Center g x) (hx : x ∈ Ioo m n) : |x| ≤ 7.50 := by
  cases h with
  | one h => exact (h.adjacent.empty x hx hc).elim
  | two h₁ hi h₂ =>
    rw [consecutive_middle h₁.adjacent h₂.adjacent hc hx]
    exact hi

theorem CentralRun.first_large {k : ℕ} (h : CentralRun S g m n U V k)
    (hm : |m| < 3.50) : LargeJump S g U := by
  have ha := abs_lt.mp hm
  cases h with
  | one hj => exact hj.large (by linarith [ha.2]) (by linarith [ha.1,hj.adjacent.ordered])
  | two hj _ _ => exact hj.large (by linarith [ha.2]) (by linarith [ha.1,hj.adjacent.ordered])

theorem CentralRun.last_large {k : ℕ} (h : CentralRun S g m n U V k)
    (hn : |n| < 3.50) : LargeJump S g V := by
  have ha := abs_lt.mp hn
  cases h with
  | one hj => exact hj.large (by linarith [ha.2,hj.adjacent.ordered]) (by linarith [ha.1])
  | two _ _ hj => exact hj.large (by linarith [ha.2,hj.adjacent.ordered]) (by linarith [ha.1])

private theorem right_run (hg : Estimator g) (hw : Location g)
    (hs : ∀ x, Minimum g x (S x)) (hc : Center g m) (hm : |m| < 3.50) :
    ∃ r U V k, 7.50 < r ∧ Center g r ∧ CentralRun S g m r U V k ∧
      (k = 1 ∨ k = 2) ∧ (m ≤ 0 → k = 2) := by
  obtain ⟨n,hp,hr⟩ := hw.next hg hc (by linarith)
  obtain ⟨U,s,t,hU⟩ := hr.switch hg
  have hj := hU.junction_of_best hs hp
  rcases lt_or_ge 7.50 n with hn|hn
  · refine ⟨n,U,U,1,hn,hp.right,.one hj,.inl rfl,?_⟩
    intro h
    exfalso
    linarith [(hw.zero _ _ hp h (by linarith)).2.1]
  have hi : |n| ≤ 7.50 := abs_le.mpr ⟨hr.touch.2,hn⟩
  obtain ⟨r,hp',hr'⟩ := hw.next hg hp.right hi
  obtain ⟨V,u,v,hV⟩ := hr'.switch hg
  have he : 7.50 < r := by linarith [hr'.span.1,hr.span.1,(abs_lt.mp hm).1]
  exact ⟨r,U,V,2,he,hp'.right,.two hj hi (hV.junction_of_best hs hp'),.inr rfl,fun _ => rfl⟩

/-- Between the first exterior risk centers l,r there are i+j switches,
hence i+j+1 branches. The two runs share the central branch through m.
L and U are its flanking switches in the original coordinates. -/
def CentralBranches (S g : ℝ → ℝ) (m : ℝ) :=
  ∃ l r a L U b i j, Center g l ∧ Center g r ∧ l < -7.50 ∧ 7.50 < r ∧
    (∀ x, Center g x → x ∈ Ioo l r → |x| ≤ 7.50) ∧
    CentralRun S g l m a L i ∧ CentralRun S g m r U b j ∧
    (i+j+1 = 4 ∨ i+j+1 = 5) ∧ L < m ∧ m < U ∧
    LargeJump S g L ∧ LargeJump S g U

theorem central_branches (hg : Estimator g) (hw : Location g)
    (hs : ∀ x, Minimum g x (S x)) (hc : Center g m) (hm : |m| < 3.50) :
    CentralBranches S g m := by
  have hs' : ∀ x, Minimum (reflect g) x (reflect S x) := by
    intro x
    simpa only [reflect,neg_neg] using reflect_minimum (hs (-x))
  obtain ⟨r,U,b,j,hr,hcr,hj,hj',hj''⟩ := right_run hg hw hs hc hm
  obtain ⟨l,V,c,i,hl,hcl,hi,hi',hi''⟩ := right_run (reflect_estimator hg)
    (hw.mirror hg) hs' (mirror_center hg hc) (by rwa [abs_neg])
  have hL := hi.unmirror hg hs
  rw [neg_neg] at hL
  refine ⟨-l,r,-c,-V,U,b,i,j,unmirror_center hg hcl,hcr,by linarith,hr,?_,hL,hj,?_,
    hL.inside.2.2,hj.inside.1,hL.last_large hm,hj.first_large hm⟩
  · intro x hx hh
    rcases lt_trichotomy x m with h|rfl|h
    · exact hL.central hx ⟨hh.1,h⟩
    · linarith
    exact hj.central hx ⟨h,hh.2⟩
  rcases le_total m 0 with h|h
  · have := hj'' h; omega
  have := hi'' (by linarith); omega

theorem best_branches (hg : Estimator g) (hw : Location g) :
    (∃ S : ℝ → ℝ, ∀ x, Minimum g x (S x)) ∧
    (∃ m, Center g m ∧ |m| < 3.50) ∧
    ∀ S : ℝ → ℝ, (∀ x, Minimum g x (S x)) →
      ∀ m, Center g m → |m| < 3.50 → CentralBranches S g m :=
  ⟨⟨fun x => (minimum_exists hg x).choose,fun x => (minimum_exists hg x).choose_spec⟩,
    hw.select hg,fun _ hs _ hc hm => central_branches hg hw hs hc hm⟩

#print axioms CentralTie.junction_of_best
#print axioms central_branches
#print axioms best_branches
end AppendixD
