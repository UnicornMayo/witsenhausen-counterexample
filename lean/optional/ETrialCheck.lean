import ETrial
namespace AppendixE.Lane.Trial
set_option maxHeartbeats 72000000
set_option maxRecDepth 30000
def test (j : ℕ) := F.near (result j) (target j) (2^32)
theorem check : (List.range 5).all test = true := by decide +kernel
#print axioms check
end AppendixE.Lane.Trial
