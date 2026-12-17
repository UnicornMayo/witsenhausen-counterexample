import MRegretGauss
open MeasureTheory Real AppendixD.Force MainPaper.Cross
example (x : ℝ) : gamma x = AppendixA.phi (x/5)/5 := rfl
example : gamma 0 < 0.07979 := gamma_peak_lt
example {ι : Type*} [Fintype ι] (J : ι → Jump) (hc : Fintype.card ι ≤ 4)
    (h : ∀ i j, i ≠ j → 5 ≤ |(J i).x-(J j).x|) (t : ℝ) :
    (∑ i, gamma ((J i).x+t)) ≤ 4*gamma 0*exp (-1/2) ∧
      4*gamma 0*exp (-1/2) < 0.194 :=
  ⟨gamma_shifted_exact J hc h t,gamma_4⟩
#print axioms gamma_shifted_exact
#print axioms gamma_peak_lt
#print axioms gamma_meas
#print axioms gamma_peak
#print axioms gamma_4
