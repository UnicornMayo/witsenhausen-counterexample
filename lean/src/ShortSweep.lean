import Input
namespace Grid

def shortRow (d : Data) (p : Rows) (i : Pos) : Bool :=
  positions.all fun j =>
    if i.val+j.val+200 ≤ 960 then true else cells d p i j
def shortSweep (d : Data) (p : Rows) : Bool := positions.all (shortRow d p)

theorem assemble {t p : Rows}
    (hh : holds (make t) p = true)
    (hs : ∀ a, single (make t) p a = true)
    (hl : ∀ i j : Pos, i.val+j.val+200 ≤ 960 → cells (make t) p i j = true)
    (hq : shortSweep (make t) p = true) :
    check t p = true := by
  simp only [check, sweep,Bool.and_eq_true,List.all_eq_true]
  refine ⟨hh, fun i _ => ⟨fun n _ => hs (i,n), fun j _ => ?_⟩⟩
  by_cases hij : i.val + j.val + 200 ≤ 960
  · exact hl i j hij
  have H := List.all_eq_true.mp hq i (List.mem_finRange _)
  have J := List.all_eq_true.mp H j (List.mem_finRange _)
  simpa only [ite_eq_right hij] using J

end Grid
