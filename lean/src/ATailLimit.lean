import ATailBounds

noncomputable section
namespace AppendixA.Tail
open Real MeasureTheory Filter Topology Set
set_option maxHeartbeats 900000

variable {ρ b : ℝ → ℝ}

theorem taylor {v : ℝ} (h : |v| ≤ 1) :
    |rem v - v^2/2| ≤ |v|^3 := by
  have e := exp_bound h (n:=3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  rw [rem,show exp v-1-v-v^2/2 = exp v-(1+v+v^2/2) by ring]
  linarith [pow_nonneg (abs_nonneg v) 3]

theorem expansion {ι : Type*} {l : Filter ι} {s r : ι → ℝ} {a : ℝ}
    (hs : Tendsto s l (𝓝 0)) (hn : ∀ᶠ i in l, s i ≠ 0) (hr : Tendsto r l (𝓝 a)) :
    Tendsto (fun i => rem (s i*r i)/(s i)^2) l (𝓝 (a^2/2)) ∧
    Tendsto (fun i => (exp (s i*r i)-1)/(s i)) l (𝓝 a) := by
  have hm : Tendsto (fun i => s i * r i) l (𝓝 0) := by simpa using hs.mul hr
  have hm' : Tendsto (fun i => |s i*r i|) l (𝓝 0) := by simpa using hm.abs
  have he : Tendsto (fun i => rem (s i*r i)/(s i)^2-(r i)^2/2) l (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun i => |s i| *|r i|^3) ?_ (by simpa using hs.abs.mul (hr.abs.pow 3))
    filter_upwards [hn,hm'.eventually (gt_mem_nhds zero_lt_one)] with i hi hv
    rw [norm_eq_abs,show rem (s i*r i)/(s i)^2 - (r i)^2/2 =
         (rem (s i*r i)-(s i*r i)^2/2)/(s i)^2 by field_simp,
         abs_div,abs_pow,div_le_iff₀ (by positivity)]
    apply (taylor (le_of_lt hv)).trans
    rw [abs_mul]
    exact le_of_eq (by ring)
  have hd : Tendsto (fun i => rem (s i*r i)/(s i)^2) l (𝓝 (a^2/2)) := by
    simpa only [sub_add_cancel,zero_add] using he.add ((hr.pow 2).div_const 2)
  refine ⟨hd,?_⟩
  have hx : Tendsto (fun i => rem (s i*r i)/(s i)^2*s i+r i) l (𝓝 a) :=
    by simpa using (hd.mul hs).add hr
  apply hx.congr'
  filter_upwards [hn] with i hi
  unfold rem
  field_simp
  ring

theorem b_limit (hc : QuadraticChange b) : Tendsto b (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C,_,hb⟩ := hc
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx : Tendsto (fun t : ℝ => b t - 1) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun t => C*t^2) ?_ (by simpa using (ht.pow 2).const_mul C)
    simpa only [norm_eq_abs] using hb
  simpa using hx.add_const 1

def moment (ρ : ℝ → ℝ) (y : ℝ) := y^2 * phi y / (1-ρ y)
def ratio (ρ b : ℝ → ℝ) (t y : ℝ) := shape ρ b t y * phi y / t^2

theorem pointwise (h : TailMask ρ) (hc : QuadraticChange b) (y : ℝ) :
    Tendsto (fun t => ratio ρ b t y) (𝓝[>] 0) (𝓝 (moment ρ y)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv : Tendsto (fun t : ℝ => t*y-t^2/2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.mul_const y).sub ((ht.pow 2).div_const 2)
  have hr : Tendsto (fun t : ℝ => y-t/2) (𝓝[>] 0) (𝓝 y) := by
    simpa using (ht.div_const 2).const_sub y
  have he := (expansion ht (eventually_mem_nhdsWithin.mono (fun _ z => ne_of_gt z)) hr).2
  simp_rw [show ∀ t : ℝ, t*(y-t/2)=t*y-t^2/2 by intro; ring] at he
  have hd : Tendsto (fun t => denom ρ (b t) t y) (𝓝[>] 0) (𝓝 (1-ρ y)) := by
    simpa [denom] using (hv.rexp.sub (ht.mul_const y)).sub ((b_limit hc).mul_const (ρ y))
  refine (((he.pow 2).mul_const (phi y)).div hd (gap h y).ne').congr ?_
  intro t
  simp only [ratio,shape,U,div_pow, Pi.div_apply]
  ring

theorem meas_shape (h : TailMask ρ) (b : ℝ → ℝ) (t : ℝ) : Measurable (shape ρ b t) := by
  have hm := h.measurable
  unfold shape U denom
  fun_prop

theorem meas_ratio (h : TailMask ρ) (b : ℝ → ℝ) (t : ℝ) : Measurable (ratio ρ b t) := by
  exact ((meas_shape h b t).mul (show Measurable phi by unfold phi; fun_prop)).div_const _

theorem phi_pos (y : ℝ) : 0 < phi y := by unfold phi; positivity

theorem moment_nonneg (h : TailMask ρ) (y : ℝ) : 0 ≤ moment ρ y :=
  div_nonneg (mul_nonneg (sq_nonneg _) (phi_pos y).le) (gap h y).le
theorem ratio_nonneg (h : TailMask ρ) {t : ℝ} (hs : Safe ρ b t) (y : ℝ) :
    0 ≤ ratio ρ b t y := div_nonneg (mul_nonneg (nonneg h hs y) (phi_pos y).le) (sq_nonneg _)
theorem meas_moment (h : TailMask ρ) : Measurable (moment ρ) := by
  have hm := h.measurable
  unfold moment phi
  fun_prop
end AppendixA.Tail
