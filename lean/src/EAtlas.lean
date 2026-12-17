import EBook
import ELookup0
import ELookup1
import ELookup2
import ELookup3
import ELookup4
import ELookup5
import ELookup6

/-! The structural data of the four reference calculations and
the three bivariate comparisons. -/
noncomputable section
namespace AppendixE.Lane
def book0 : Book := ⟨Case0.f,Case0.g,Case0.pick,Case0.field,Case0.line⟩
def book1 : Book := ⟨Case1.f,Case1.g,Case1.pick,Case1.field,Case1.line⟩
def book2 : Book := ⟨Case2.f,Case2.g,Case2.pick,Case2.field,Case2.line⟩
def book3 : Book := ⟨Case3.f,Case3.g,Case3.pick,Case3.field,Case3.line⟩

def atlas : Face → Page
  | .inner => page Case4.f Case4.g Case4.pick (3*2^92) book0 book1
  | .outer => page Case5.f Case5.g Case5.pick (12*2^92) book2 book3
  | .terminal => page Case6.f Case6.g Case6.pick (12*2^92) book2 book3

theorem atlas_valid (h₀ : book0.Valid) (h₁ : book1.Valid)
    (h₂ : book2.Valid) (h₃ : book3.Valid) : ∀ f, (atlas f).valid
  | .inner => page_valid rfl h₀ h₁
  | .outer => page_valid rfl h₂ h₃
  | .terminal => page_valid rfl h₂ h₃

#print axioms atlas_valid
end AppendixE.Lane
