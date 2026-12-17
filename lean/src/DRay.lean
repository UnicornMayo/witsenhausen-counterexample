import DJunction
import DResponse
import DBest

/-! A ray starts at the selected center. Its index is the number of
initial switches, up to the first exterior center. Chain counts the
subsequent additions. The two rays share their first retained group. -/
noncomputable section
namespace AppendixD
open AppendixA AppendixB Set MeasureTheory
set_option maxHeartbeats 2000000
variable {S g : ℝ → ℝ} {l m n L U V a b s t z w x : ℝ}

inductive Ray (S g : ℝ → ℝ) (m L U z : ℝ) : ℕ → Prop where
  | one {n V w : ℝ} {j : ℕ}
      (row : Interior S g m L U z)
      (first : Junction S g m n U) (link : Link z U w)
      (tail : Chain S g n U V w j) (cap : j ≤ 2) : Ray S g m L U z 1
  | two {n r V W w v : ℝ} {j : ℕ}
      (row : Interior S g m L U z)
      (first : Junction S g m n U) (link : Link z U w)
      (second : Interior S g n U V w)
      (next : Junction S g n r V) (nextLink : Link w V v)
      (tail : Chain S g r V W v j) (cap : j ≤ 2) : Ray S g m L U z 2

theorem Ray.end_group {k : ℕ} (h : Ray S g m L U z k) :
    ∃ y c q u, U ≤ q ∧ Exterior S g y c q u ∧ Last S g y q u := by
  cases h with
  | one _ _ _ tail _ =>
    obtain ⟨y,c,q,u,hq,he,hl⟩ := tail.terminal
    exact ⟨y,c,q,u,(tail.row.seg.left.trans tail.row.seg.right).le.trans hq,he,hl⟩
  | two _ _ _ second _ _ tail _ =>
    obtain ⟨y,c,q,u,hq,he,hl⟩ := tail.terminal
    exact ⟨y,c,q,u,(second.seg.left.trans second.seg.right).le.trans
      ((tail.row.seg.left.trans tail.row.seg.right).le.trans hq),he,hl⟩

theorem Ray.flank {k : ℕ} (h : Ray S g m L U z k) (hm : |m| < 3.50) :
    ∃ n s t, CentralTie g m n U s t ∧ 5.43 < t-s := by
  have hh : ∃ n, Junction S g m n U := by
    cases h with
    | one _ j _ _ _ => exact ⟨_,j⟩
    | two _ j _ _ _ _ _ _ => exact ⟨_,j⟩
  obtain ⟨n,hj⟩ := hh
  obtain ⟨s,t,ht,_,_,_,_,hb⟩ := hj.limits
  exact ⟨n,s,t,ht,hb (by linarith [(abs_lt.mp hm).2])
    (by linarith [(abs_lt.mp hm).1,hj.adjacent.ordered])⟩

theorem build_ray (hS : Response S g) (ho : Force.Optimal S g) (hw : Location g)
    (hm : |m| < 3.50) (hL : CentralTie g l m L a b) (hU : CentralTie g m n U s t)
    (hp : Consecutive g m n) :
    ∃ k, Ray S g m L U (groupMean S L U) k ∧ (k=1 ∨ k=2) ∧ (m ≤ 0 → k=2) := by
  have hg := hS.fit.regular
  have hi := interior_group hS hL hU
  have hj := hU.junction hS hp
  rcases lt_or_ge 7.50 n with hn|hn
  · obtain ⟨V,w,j,hc,ht⟩ := retain hS ho (hU.incoming hS hn)
    have hshift : |w-n| < 0.160 := abs_lt.mpr ⟨ht.row.shift.1,by linarith [ht.row.shift.2]⟩
    refine ⟨1,.one hi hj (hU.link hi.shift hshift (.inl hm)) ht hc,.inl rfl,?_⟩
    intro h
    exfalso
    linarith [(hw.zero _ _ hp h (by linarith)).2.1]
  have hpos : 0 < n := by linarith [hU.located.span.1,(abs_lt.mp hm).1]
  obtain ⟨r,hp',hrs⟩ := hw.next hg hp.right (abs_le.mpr ⟨by linarith,hn⟩)
  have he : 7.50 < r := by linarith [hrs.span.1,hU.located.span.1,(abs_lt.mp hm).1]
  obtain ⟨V,u,v,hV⟩ := hrs.switch hg
  have hi' := interior_group hS hU hV
  obtain ⟨W,w,j,hc,ht⟩ := retain hS ho (hV.incoming hS he)
  have hshift : |w-r| < 0.160 := abs_lt.mpr ⟨ht.row.shift.1,by linarith [ht.row.shift.2]⟩
  exact ⟨2,.two hi hj (hU.link hi.shift (by linarith [hi'.shift]) (.inl hm))
    hi' (hV.junction hS hp') (hV.link hi'.shift hshift (.inr hpos.le)) ht hc,
    .inr rfl,fun _ => rfl⟩

/-- In physical coordinates the central group is [L,U], with mean z.
Use (-U,-L,-z) on the left, so that all inequalities in Link and Last
have the same orientation. The center is counted just once. -/
def Continued (S g : ℝ → ℝ) (m : ℝ) :=
  ∃ L U z k j, Interior S g m L U z ∧ Ray S g m L U z k ∧
    Ray (reflect S) (reflect g) (-m) (-U) (-L) (-z) j ∧
    (k+j+1=4 ∨ k+j+1=5)

theorem continuation (hS : Response S g) (ho : Force.Optimal S g) (hw : Location g)
    (hc : Center g m) (hm : |m| < 3.50) : Continued S g m := by
  have hg := hS.fit.regular
  have hS' := hS.mirror
  have hw' := hw.mirror hg
  have hm' : |-m| < 3.50 := by rwa [abs_neg]
  obtain ⟨n,hp,hr⟩ := hw.next hg hc (by linarith)
  obtain ⟨U,s,t,hU⟩ := hr.switch hg
  obtain ⟨l,hp',hl⟩ := hw'.next hS'.fit.regular (mirror_center hg hc) (by linarith)
  obtain ⟨V,a,b,hV⟩ := hl.switch hS'.fit.regular
  have hL := hV.mirror
  rw [reflect_twice,neg_neg] at hL
  obtain ⟨k,hk,hk',hk''⟩ := build_ray hS ho hw hm hL hU hp
  obtain ⟨j,hj,hj',hj''⟩ := build_ray hS' ho.mirror hw' hm' hU.mirror hV hp'
  have he : groupMean (reflect S) (-U) V = -groupMean S (-V) U := by
    simpa only [neg_neg] using mirror_groupMean S (-V) U
  rw [he] at hj
  refine ⟨-V,U,_,k,j,interior_group hS hL hU,hk,by simpa only [neg_neg] using hj,?_⟩
  rcases le_total m 0 with h|h
  · have := hk'' h; omega
  have := hj'' (by linarith); omega

theorem both_sides (hS : Response S g) (ho : Force.Optimal S g) (hw : Location g) :
    ∃ m, Center g m ∧ |m| < 3.50 ∧ Continued S g m := by
  obtain ⟨m,hc,hm⟩ := hw.select hS.fit.regular
  exact ⟨m,hc,hm,continuation hS ho hw hc hm⟩

/-- The deterministic optimum need only be a measurable sender. We
choose a pointwise minimizing version on a null set and preserve every
value at which it already minimizes. -/
theorem appendix_d (hs : Measurable S) (ho : Force.Optimal S (Bayes.fit Bayes.source S))
    (hw : Location (Bayes.fit Bayes.source S)) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ T =ᵐ[Bayes.source] S ∧
      Bayes.fit Bayes.source T = Bayes.fit Bayes.source S ∧
      (∀ x, Minimum (Bayes.fit Bayes.source S) x (S x) → T x = S x) ∧
      Force.Optimal T (Bayes.fit Bayes.source S) ∧
      Response T (Bayes.fit Bayes.source S) ∧
      (∃ m, Center (Bayes.fit Bayes.source S) m ∧ |m| < 3.50) ∧
      ∀ m, Center (Bayes.fit Bayes.source S) m → |m| < 3.50 →
        Continued T (Bayes.fit Bayes.source S) m := by
  have hg := (Bayes.fitted_source hs).regular
  obtain ⟨T,hm,he,hv,hr⟩ := representative hs (g:=Bayes.fit Bayes.source S)
    (fun _ => rfl) (ho.best_ae hs hg)
  have ht := ho.congr he.symm
  exact ⟨T,hm,he,Bayes.fit_congr hm.monotone.measurable hs he,hv,ht,hr,hw.select hg,
    fun _ hc h => continuation hr ht hw hc h⟩
#print axioms Ray.end_group
#print axioms Ray.flank
#print axioms continuation
#print axioms appendix_d
end AppendixD
