import DLimits
import DWindow

/-! The initial branches carry the sharp analytic conclusion through
their one-sided limits. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set Topology Filter
set_option maxHeartbeats 1600000
variable {S g : ℝ → ℝ} {l m n L U V a b s t z w x : ℝ}

structure Portion (S g : ℝ → ℝ) (m L U : ℝ) : Prop where
  fixed : S m = m
  interval : m ∈ Icc L U
  ordered : StrictMonoOn (branch g m) (Icc L U)
  analytic : AnalyticOnNhd ℝ (branch g m) (Icc L U)
  derivative : ∀ x ∈ Icc L U, HasDerivAt (branch g m) (rate g m x) x ∧
    0 < rate g m x ∧ rate g m x < 0.266
  actions : ∀ x ∈ Icc L U, Short g m x (branch g m x) ∧ risk g (branch g m x) < 0.27

theorem portion (hS : Response S g) (hc : Accurate g m) (hm : m ∈ Icc L U)
    (hs : ∀ x ∈ Icc L U, Short g m x (branch g m x))
    (hr : ∀ x ∈ Icc L U, risk g (branch g m x) < 0.27) : Portion S g m L U := by
  have hg := hS.fit.regular
  exact ⟨hc.fixed hg (hS.best m),hm,
    fun _ ha _ hb hh => action_order hg (hs _ ha).best (hs _ hb).best hh,
    fun _ hx => ((hs _ hx).smooth hg hS.analytic).1,
    fun x hx => by
      obtain ⟨_,hd,hp,hb⟩ := (hs _ hx).smooth hg hS.analytic
      exact ⟨hd,hp,hb (hr x hx)⟩,fun x hx => ⟨hs x hx,hr x hx⟩⟩

structure Junction (S g : ℝ → ℝ) (m n U : ℝ) : Prop where
  adjacent : Consecutive g m n
  left : Portion S g m m U
  right : Portion S g n U n
  before : EqOn S (branch g m) (Ico m U)
  after : EqOn S (branch g n) (Ioc U n)
  only : ∀ x ∈ Icc m n, x ≠ U → ∃! s, Minimum g x s
  limits : ∃ s t, CentralTie g m n U s t ∧
    (∀ u, Minimum g U u ↔ u = s ∨ u = t) ∧
    Tendsto S (𝓝[<] U) (𝓝 s) ∧ Tendsto S (𝓝[>] U) (𝓝 t) ∧
    5.03 < t-s ∧ (m ≤ 4.75 → -4.75 ≤ n → 5.43 < t-s)

theorem CentralTie.junction (h : CentralTie g m n U s t) (hS : Response S g)
    (hc : Consecutive g m n) : Junction S g m n U := by
  have hg := hS.fit.regular
  have hl (x : ℝ) (hx : x ∈ Ico m U) := h.before hx (hS.best x)
  have hr (x : ℝ) (hx : x ∈ Ioc U n) := h.after hx (hS.best x)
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
  obtain ⟨h₁,h₂⟩ := h.limits hS.best
  refine ⟨hc,portion hS h.pair.left ⟨le_rfl,h.inside.1.le⟩ ha (fun x hx =>
    h.sharp ⟨hx.1,hx.2.trans h.inside.2.le⟩ (ha x hx).best),
    portion hS h.pair.right ⟨h.inside.2.le,le_rfl⟩ hb (fun x hx =>
      h.sharp ⟨h.inside.1.le.trans hx.1,hx.2⟩ (hb x hx).best),
    fun x hx => ((hl x hx).value hg).symm,fun x hx => ((hr x hx).value hg).symm,?_,
    s,t,h,fun _ => h.exact_two,h₁,h₂,h.jump_all,h.jump_flank⟩
  exact fun x hx hne => ⟨S x,hS.best x,fun _ hv => h.unique_off hx hne hv (hS.best x)⟩

theorem CentralTie.mirror (h : CentralTie g m n U s t) :
    CentralTie (reflect g) (-n) (-m) (-U) (-t) (-s) := by
  have hh := h.located.mirror
  exact ⟨⟨⟨reflect_estimator h.pair.est,hh.left,hh.right,neg_lt_neg h.pair.lt,
    by linarith [hh.span.2]⟩,⟨neg_lt_neg h.inside.2,neg_lt_neg h.inside.1⟩,
    h.right.mirror,h.left.mirror⟩,hh⟩

theorem CentralTie.link (h : CentralTie g m n U s t) (hz : |z-m| < 0.114)
    (hw : |w-n| < 0.160) (hm : |m| < 3.50 ∨ 0 ≤ m) : Link z U w := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hz
  obtain ⟨hc,hd⟩ := abs_lt.mp hw
  obtain ⟨⟨he,hf⟩,hi,hj⟩ := h.distances
  obtain ⟨hk,hl⟩ := h.located.span
  have h₁ := h.located.touch.1
  have h₂ : -3.50 < m ∧ -0.96 ≤ U := by
    rcases hm with h₃|h₃
    · exact ⟨(abs_lt.mp h₃).1,by linarith [(abs_lt.mp h₃).1,h.radius_first h₃]⟩
    exact ⟨by linarith,by linarith⟩
  obtain ⟨_,_⟩ := h₂
  constructor <;> constructor <;> linarith

#print axioms CentralTie.junction
#print axioms CentralTie.link
end AppendixD
