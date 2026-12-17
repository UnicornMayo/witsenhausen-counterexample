import SampleSound
import Receipts

theorem Grid.samples_ok [Grid.Receipts] : Grid.ValidSamples Grid.inputs :=
  BinaryBox.good_samples _ Grid.Receipts.sample_check

#print axioms Grid.samples_ok
