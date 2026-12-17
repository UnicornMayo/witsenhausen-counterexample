import FinishCheck
import Minima
namespace Grid
open OrderedPath

def EndsAt (d : Data) (i : Pos) (c : Int) :=
  ∃ n : Mark, Through (graph d) (.finish (i,n)) c

theorem finish_exact_core {d : Data} {p : Rows} (gd : Good d)
    (hs : Grid.sweep d p = true) (ht : finishHits d p = true) (i : Pos) :
    Least (EndsAt d i) (finish p i) := by
  have b := bellman gd hs
  constructor
  · obtain ⟨n,_,hw⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp ht i (List.mem_finRange _))
    have he := of_decide_eq_true hw
    exact ⟨n,_, attained b _,he⟩
  · rintro c ⟨n,u,hu,hc⟩
    have hlo := prefix_lower b hu
    have hs' := (site hs (i,n)).2.2.1
    rw [hc]
    exact hs'.trans (Int.add_le_add_right hlo _)

theorem finish_exact {t p : Rows} (h : check t p = true)
    (ht : finishHits (make t) p = true) (i : Pos) :
    Least (EndsAt (make t) i) (finish p i) := by
  simp only [check, Bool.and_eq_true] at h
  exact finish_exact_core (estimate_grid t) h.2 ht i
#print axioms finish_exact
end Grid
