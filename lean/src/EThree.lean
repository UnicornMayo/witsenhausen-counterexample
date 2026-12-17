import ERows

/-! Three distinct occurrences, two incident to the central group and
one following a first spacing on the nonpositive side. -/
noncomputable section
namespace AppendixE
open Set
set_option maxHeartbeats 1800000

theorem three_density {x y w : Edge} {b : ℝ} (hb : b ∈ Icc 0 3.75)
    (hx : x.z = -b) (hy : y.z = b) (hw : w.z = x.w)
    (hd : x.d ∈ Ioo 6.46 6.59) (he : y.d ∈ Ioo 6.4 6.70)
    (hf : w.d ∈ Ioo 6.4 7) :
    0.138 < x.density + w.density + y.density := by
  have hw' : w.z = x.d-b := by rw [hw,Edge.d,hx];ring
  have h1 : γ (3.35+b) ≤ y.density := gamma_anti (abs_le.mpr
    ⟨by linarith [hb.1,he.1],by linarith [he.2]⟩)
  have h2 : γ (10.09-b) ≤ w.density := gamma_anti (abs_le.mpr
    ⟨by linarith [hb.2,hf.1,hd.1],by linarith [hd.2,hf.2]⟩)
  have h3 : x.density = γ (x.d/2-b) := by
    unfold Edge.density D
    rw [hx,show -b+x.d/2=x.d/2-b by ring]
  have hh := triple_density hb (c:=x.d/2) ⟨by linarith [hd.1],by linarith [hd.2]⟩
  linarith only [hh,h1,h2,h3]

theorem total_bounds {z : ℝ} {l : List Edge} (h : Sequence z l) :
    0 ≤ total Edge.density l ∧ 0 ≤ total Edge.base l :=
  ⟨total_nonneg (fun a _ => a.weight.le),total_nonneg (fun _ ha => (h.all _ ha).base)⟩

theorem three_oriented {l r : List Edge} {b : ℝ} (hb : b ∈ Icc 0 3.75)
    (hl : Sequence (-b) l) (hr : Sequence b r) (hlc : Long l) (hrc : Long r) :
    0.138 < total Edge.density (l++r) ∧ 2.02/1000000 < total Edge.base (l++r) := by
  obtain ⟨x,xs,rfl,hx,hd,ht⟩ := hl.left hb hlc
  obtain ⟨y,ys,rfl,hy,he,hu⟩ := hr.right hb hrc
  have hw : x.w ∈ Icc 2.71 6.59 := by
    have hv : x.w = x.d-b := by rw [Edge.d,hx];ring
    exact ⟨by linarith [hb.2,hd.1],by linarith [hb.1,hd.2]⟩
  obtain ⟨w,ws,rfl,hw',hg,hv⟩ := ht.cons (by linarith [hw.2])
  obtain ⟨hf,hp⟩ := hlc.tail.on_edge
  have hw₀ : w.z ∈ Icc 2.71 6.59 := hw'.symm ▸ hw
  have hw₁ := third (d:=w.d) hw₀ ⟨hf.le,hg.gap.2⟩ hp
  have h₀ := three_density hb hx hy hw' hd ⟨hrc.on_edge.1,he⟩ ⟨hf,hw₁⟩
  have h₁ : 14.66/1000000 * x.density < x.base := by
    unfold Edge.base
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (sigma_near (abs_le.mpr
      ⟨by linarith [hb.2],by linarith [hb.1]⟩)) x.weight
  have h₂ : 14.66/1000000 * w.density < w.base := by
    unfold Edge.base
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (sigma_near (abs_le.mpr
      ⟨by linarith [hw₀.1],hw₀.2⟩)) w.weight
  have h₃ : 14.66/1000000 * y.density < y.base := by
    unfold Edge.base
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (sigma_near (abs_le.mpr
      ⟨by linarith [hb.1],by linarith [hb.2]⟩)) y.weight
  obtain ⟨h₄,h₅⟩ := total_bounds hu
  obtain ⟨h₆,h₇⟩ := total_bounds hv
  rw [total_append,total_append]
  simp only [total_cons]
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem recover {l r : List Edge} {z : ℝ} (hz : |z| ≤ 3.75)
    (hl : Sequence z l) (hr : Sequence (-z) r) (hlc : Long l) (hrc : Long r) :
    0.138 < total Edge.density (l++r) ∧ 2.02/1000000 < total Edge.base (l++r) := by
  rcases _root_.le_total z 0 with h|h
  · have hh : Sequence (- -z) l := by simpa
    exact three_oriented ⟨by linarith,by linarith [(abs_le.mp hz).1]⟩ hh hr hlc hrc
  have hv := three_oriented ⟨h,(abs_le.mp hz).2⟩ hr hl hrc hlc
  rw [total_append,total_append,add_comm (total Edge.density _),add_comm (total Edge.base _)] at hv
  rwa [total_append,total_append]

#print axioms recover
end AppendixE
