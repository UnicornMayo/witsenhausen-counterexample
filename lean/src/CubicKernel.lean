import CubicEval
import CubicRefine

theorem CubicBox.kernel_audit : CubicBox.audit Packed.data = true :=
  CubicKernel.audit_of_scan Packed.data Packed.get Packed.read
    CubicKernel.all_first CubicKernel.all_second

#print axioms CubicBox.kernel_audit

