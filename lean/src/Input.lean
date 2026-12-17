import Hints
namespace Grid

def inputs := Packed.data
def candidates := Packed.hints

def holds (d : Data) (p : Rows) : Bool := 
  let z : V := (939,24)
  let s : V := (630,10)
  let b : V := (130,14)
  let u : V := (630,6)
  let v : V := (179,2)
  decide (pot p z + right d z = globalNet+delta ∧
    pot p s + right d s = spanNet+delta ∧
    pot p s + gap d s b + pot p b = longNet+delta ∧
    pot p u + gap d u v + pot p v = shortNet+delta)
def check (t p : Rows) : Bool :=
  let d := make t
  holds d p && sweep d p

end Grid
