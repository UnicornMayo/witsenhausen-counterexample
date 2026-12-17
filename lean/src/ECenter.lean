import ERayTail
import ERayJoin
import EFitEnds

/-! Join both directional sums. The center uses both outgoing slots
and is paid for only once. Recover disjoint one-sided receiver shares
in the terminal groups. -/
noncomputable section
namespace AppendixE.Fold
open Set MeasureTheory AppendixD Fit Price
open AppendixA hiding mass
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

variable {S g f : ℝ → ℝ} {p q z m s w v b : ℝ} {l r : List Edge}

theorem center (hs : Response S g) (hf : Estimator f) (hr : Retained S g m p q z)
    (hl : Retained (reflect S) (reflect g) (-m) (-q) (-p) (-z))
    (he : Physical ⟨p,q,s,z,w⟩) (ha : Physical ⟨-q,-p,v,-z,b⟩) :
    0.16691*mass p q +
      paidPart S p q (localGroup z (neg (forward ⟨-q,-p,v,-z,b⟩)) (forward ⟨p,q,s,z,w⟩)) +
      portal (outgoing ha) (outgoing he) (-z) (-q) (-p)
        (displacement hs.mirror hl 1 (by norm_num)) (reflect f) +
      portal (outgoing he) (outgoing ha) z p q
        (displacement hs hr 1 (by norm_num)) f ≤ costPart S f p q := by
  have hh : |z| ≤ 26 := by
    have hm : z ∈ Icc (-3.75) 17 := he.1.within.mean
    exact abs_le.mpr ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have hu : z-p ≤ 4.40 := he.1.first
  rw [← mirror_displacement hs hr hl]
  exact portal_local End.Ref.referenceBounds hs hr hh ⟨by linarith [show 1.90 ≤ z-p from he.2.1],by linarith⟩
    ⟨by linarith [show 1.90 ≤ q-z from he.1.link.left.1],he.1.link.left.2⟩ (outgoing ha) (outgoing he) (.inl rfl) hf

theorem both (hs : Response S g) (hf : Estimator f) (h : Observed S g m p q z l r) :
    0.16691 + controlSavings S (locals l r) (retained p q l r) +
      total netPrice (l++r) + tailPrice l + tailPrice r - out l q z - out r (-p) (-z) ≤
      costPart S f (-endpoint r (-p)) (endpoint l q) := by
  obtain ⟨n,s,w,t,rfl,hr⟩ := first h.right (by linarith [(abs_le.mp h.start).2])
  obtain ⟨j,v,b,u,rfl,hl⟩ := first h.left (by linarith [(abs_le.mp h.start).1])
  let e : Edge := ⟨p,q,s,z,w⟩
  let a : Edge := ⟨-q,-p,v,-z,b⟩
  have hu : ∀ x ∈ e::t, Physical x := fun x hx => h.physical x (List.mem_append_left _ hx)
  have hv : ∀ x ∈ a::u, Physical x := fun x hx => h.physical x (List.mem_append_right _ hx)
  have he := hu e List.mem_cons_self
  have ha := hv a List.mem_cons_self
  have hc := center hs hf h.right.row h.left.row he ha
  have hR := ray hs hf hr (fun x hx => hu x (List.mem_cons_of_mem _ hx)) he
    (outgoing ha) (displacement hs h.right.row 1 (by norm_num))
  have hL := ray hs.mirror (reflect_estimator hf) hl (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ha
    (outgoing he) (displacement hs.mirror h.left.row 1 (by norm_num))
  have hp := (reaches h.right).1.le
  have hq := (reaches hr).1.le.trans (reaches hr).2
  have hn := (reaches hl).1.trans_le (reaches hl).2
  have hln : -endpoint u v ≤ p := by linarith
  have hsum := split (monotone hs) e a t u hn hp hq
  have hflip := cost_refl S f hn
  rw [neg_neg] at hflip
  have hcost := cost_join (monotone hs) hf hln hp
  have hcost' := cost_join (monotone hs) hf (hln.trans hp) hq
  have hprice := run_eq e t q z
  have hprice' := run_eq a u (-p) (-z)
  have hm := masses p q (endpoint u v) (endpoint t s)
  simp only [e,a,endpoint,total_append] at hR hL hsum hprice hprice' hc ⊢
  linarith only [hR,hL,hsum,hprice,hprice',hc,hm,hcost,hcost',hflip]

#print axioms both
end AppendixE.Fold
