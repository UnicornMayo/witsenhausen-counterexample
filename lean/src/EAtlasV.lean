import EAtlas
import EFitLaneBook
noncomputable section
namespace AppendixE.Lane
def revise (b : Book) (r : List ℤ) : Book :=
  { b with line := fun i => { b.line i with error := r[i]?.getD 0 } }
def line0 := revise book0 [1099511627776, 9802731088901, 2382635580888, 2858207997680, 116230696715523, 352493504430973, 4892512209120, 198510105486173, 601350102626812, 57044149507287]
def line1 := revise book1 [1099511627776, 16480757265828, 4004866251803, 2618417184536, 107628683677986, 328167009675528, 10164816940748, 421435770976137, 1290519685502682, 85264905237786]
def line2 := revise book2 [1099511627776, 205559973829067, 55215657089723, 36179024959538, 1552276050040395, 4836647864851305, 103418546489837, 4862018845760831, 15853056179256383, 4476149853772443]
def line3 := revise book3 [1099511627776, 682452414660327, 155889341024085, 24761262164358, 1100447393353707, 3489435064685081, 387680703148367, 21111287742249710, 74909166304211852, 14201724688102710]

def pages : Face → Page
  | .inner => page Case4.f Case4.g Case4.pick (3*2^92) line0 line1
  | .outer => page Case5.f Case5.g Case5.pick (12*2^92) line2 line3
  | .terminal => page Case6.f Case6.g Case6.pick (12*2^92) line2 line3

theorem pages_valid (h₀ : line0.Valid) (h₁ : line1.Valid)
    (h₂ : line2.Valid) (h₃ : line3.Valid) : ∀ f, (pages f).valid
  | .inner => page_valid rfl h₀ h₁
  | .outer => page_valid rfl h₂ h₃
  | .terminal => page_valid rfl h₂ h₃

#print axioms pages_valid
end AppendixE.Lane
