import KernelData
import KernelSound

namespace SourceKernel
theorem actual_source : Accurate Packed.data :=
  verified_sound Packed.read all_entries
#print axioms actual_source
end SourceKernel
