import IntegerGrid
namespace Grid

/-- Optional exactness check on each of the 961 auxiliary row minima.
The main Bellman proof needs only a lower bound from each row. -/
def finishHits (d : Data) (p : Rows) : Bool :=
  positions.all fun i => labels.any fun n =>
    decide (finish p i = pot p (i,n) + right d (i,n))

end Grid
