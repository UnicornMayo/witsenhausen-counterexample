import EHCChart00
import EHCChart01
import EHCChart02
import EHCChart03
import EHCChart04
import EHCChart05
import EHCChart06
import EHCChart07
import EHCChart08
import EHCChart09
import EHCChart10
import EHCChart11
import EHCChart12
import EHCChart13
import EHCChart14
import EHCChart15
import EHCChart16
import EHCChart17
import EHCChart18

/-! All 19 error tables. The conversion accepts arbitrary expansion
hints, and refuses any out-of-range table index or unproved input. -/
noncomputable section
namespace AppendixE.Lane
open Chart
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace Chart
def panels : List Panel := [panel00, panel01, panel02, panel03, panel04, panel05, panel06, panel07, panel08, panel09, panel10, panel11, panel12, panel13, panel14, panel15, panel16, panel17, panel18]

theorem all_checked : ∀ p ∈ panels, p.test = true := by
  simp only [panels,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨proved00, proved01, proved02, proved03, proved04, proved05, proved06, proved07, proved08, proved09, proved10, proved11, proved12, proved13, proved14, proved15, proved16, proved17, proved18⟩

theorem count : panels.length = 19 := rfl

theorem bound {p : Panel} {x y d l : ℝ} {k : ℕ} (hp : p ∈ panels)
    (hd : p.gap.In p.F x y d) (hl : p.logRatio.In p.F x y l) (hk : k < 6) :
    (p.out k).In p.F x y (Series.heat d l k) :=
  Panel.sound (all_checked p hp) hd hl hk

end Chart

def Format.samePanel (F G : Format) : Prop :=
  F.w = G.w ∧ F.m = G.m ∧ F.n = G.n ∧ F.k = G.k

instance (F G : Format) : Decidable (F.samePanel G) := by
  unfold Format.samePanel; infer_instance

theorem Format.samePanel.eq {F G : Format} (h : F.samePanel G) : F = G := by
  cases F; cases G
  simp only [Format.samePanel] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

def Format.usePanel (F : Format) (p : Panel) (k : ℕ) (a b : Model) : Model :=
  if F.samePanel p.F ∧ k < 6 ∧ p.gap.test F a ∧ p.logRatio.test F b then
    (p.out k).model F else none

def Format.heatPanel (F : Format) (j k : ℕ) (a b : Model) : Model :=
  match panels[j]? with
  | none => none
  | some p => F.usePanel p k a b

variable {F : Format} {x y d l : ℝ} {a b : Model}

theorem Format.Valid.usePanel (hd : F.Valid x y a d) (hl : F.Valid x y b l)
    {p : Panel} (hp : p.test) (k : ℕ) :
    F.Valid x y (F.usePanel p k a b) (Series.heat d l k) := by
  unfold Format.usePanel
  split
  next h =>
    have he := h.1.eq
    subst F
    exact Panel.apply hp hd hl h.2.2.1 h.2.2.2 h.2.1
  exact fail

theorem Format.Valid.heatPanel (hd : F.Valid x y a d) (hl : F.Valid x y b l) (j k : ℕ) :
    F.Valid x y (F.heatPanel j k a b) (Series.heat d l k) := by
  unfold Format.heatPanel
  split
  · exact fail
  next p hp =>
    exact hd.usePanel hl (Chart.all_checked p (List.mem_of_getElem? hp)) k

#print axioms Chart.bound
#print axioms Format.Valid.heatPanel
end AppendixE.Lane
