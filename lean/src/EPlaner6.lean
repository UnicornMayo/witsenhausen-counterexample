import EHeatTransfer
noncomputable section
namespace AppendixE.Laplace
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
private def pr62 : Sign.Grid :=
  [[33361267439342031, 23112568136136600, 3201816794909430000, 787659791292000000, 701509700100000000, 190541340000000000, 96233000000000000],
   [3732776626423196016, 1561517462431238400, 3572196574361280000, 1037154621888000000, 785723198400000000, 0, 0],
   [4323098534261627808, 1522334636311948800, 2395920299310720000, 76826268288000000, 58201718400000000, 0, 0],
   [2552426292443876352, 209090371772620800, 316803593594880000, 0, 0, 0, 0],
   [454506382264144896, 7744087843430400, 11733466429440000, 0, 0, 0, 0],
   [31933802234363904, 0, 0, 0, 0, 0, 0],
   [788488944058368, 0, 0, 0, 0, 0, 0]]

theorem planer62 : Plane A 6.75 (-6.75) 0.28 2.76 48.1165 := by
  apply of_grid 2.22 pr62 96000000000000000 (by norm_num) (by decide +kernel)
  intro x y
  simp only [pr62,HalfPlane.eval,Sign.read,Int.cast_ofNat,Int.cast_zero,cubic,energy,A]
  ring

theorem charger62 : Rate 0.28 2.76 48.1165 2 0.696164681 := by
  apply rate (r:=0.06329612765) (by norm_num) (by norm_num) (by norm_num)
  · apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  · norm_num [moment,U,F,E]
  · norm_num [moment,U,F,E]

private def pr63 : Sign.Grid :=
  [[994994088152375, 1124041437920625, 11090619909881250, 8849828010640625, 4396836264843750, 1350216533203125, 184455810546875],
   [1906142995886550, 4732087310329500, 9583897215926250, 5016853255687500, 1004029867968750, 0, 0],
   [2911196015240760, 4442137176176700, 2499859271400000, 362938204125000, 74372582812500, 0, 0],
   [1536568683261144, 630015077564400, 269883228510000, 0, 0, 0, 0],
   [262229449763232, 24389447317200, 9995675130000, 0, 0, 0, 0],
   [18136152955872, 0, 0, 0, 0, 0, 0],
   [447806245824, 0, 0, 0, 0, 0, 0]]

theorem planer63 : Plane B 6.75 (-6.75) 0.16 2.73 75.5531 := by
  apply of_grid 2.3 pr63 117187500000000 (by norm_num) (by decide +kernel)
  intro x y
  simp only [pr63,HalfPlane.eval,Sign.read,Int.cast_ofNat,Int.cast_zero,cubic,energy,B,A]
  ring

theorem charger63 : Rate 0.16 2.73 75.5531 6 0.342627523 := by
  apply rate (r:=0.06522359279) (by norm_num) (by norm_num) (by norm_num)
  · apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  · norm_num [moment,U,F,E]
  · norm_num [moment,U,F,E]

end AppendixE.Laplace
