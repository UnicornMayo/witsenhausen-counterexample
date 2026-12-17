import Input

namespace Grid

def hatTotal (t : Rows) : Int :=
  ((List.range 3201).map (fun j : Nat => mu t ((j:Int)-1600))).sum

end Grid
