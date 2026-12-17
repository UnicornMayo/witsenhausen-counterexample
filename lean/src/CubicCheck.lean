import IntegerGrid
namespace CubicBox
def check (p q r T c : Rat) : Bool :=
  let u := min T ((q-r*T)/(2*r))
  let D := q^2-3*r*p
  let v := c*(27*r^2) - 2000000000*(q^3-3*q*D)
  decide (0 < r ∧ 0 ≤ T ∧ r*T ≤ q ∧ 0 ≤ p ∧
    ((u*(2*q-3*r*u) ≤ p ∧ 2000000000*(p*T-q*T^2+r*T^3) ≤ c) ∨
     (p ≤ u*(2*q-3*r*u) ∧ 0 ≤ v ∧ 4*2000000000^2*D^3 ≤ v^2)))
def audit (t : Grid.Rows) : Bool :=
  (List.range 25).all (fun n =>
    let m := (Grid.mark n:Rat)
    (List.range 865).all fun j =>
      check j (2078+57*m) (1040+160*m) (23/50) (2000*(Grid.readAt t (39+n) j : Rat))) &&
  (List.range 13).all (fun s =>
    let n := 25+s
    let m := (Grid.mark n:Rat)
    let r := 1031-15*m
    (List.range 321).all fun j =>
      let b := (Grid.readAt t (39+n) j:Rat) - j^2*(12500:Rat)
      decide (b ≤ 620000000) &&
        check (6*j) (240+3*r) r (9/5) (6000*(m*10000000-b)))
end CubicBox
