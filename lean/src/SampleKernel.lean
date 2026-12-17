import SampleBlocks
import SampleProof

/-- Kernel-checked Gaussian sample floors for all 88 site spacings,
65 observation offsets and two label classes. -/
theorem sample_check : BinaryBox.audit Packed.data = true :=
  SampleNat.audit_of Packed.get Packed.data Packed.read SampleNat.checked

#print axioms sample_check
