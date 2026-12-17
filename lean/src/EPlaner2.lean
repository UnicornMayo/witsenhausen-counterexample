import EHeatTransfer
noncomputable section
namespace AppendixE.Laplace
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
private def pr22 : Sign.Grid :=
  [[57019410345125, 14303009305500, 665622974011500, 155574353044000, 135513171150000, 37271055000000, 18270125000000],
   [483842662747350, 246185005719600, 628481412656400, 181584579960000, 133518073500000, 0, 0],
   [632595542530335, 240634243022280, 376843252275000, 15653843100000, 11510178750000, 0, 0],
   [370518979610052, 38132761791600, 56077590870000, 0, 0, 0, 0],
   [73160952130035, 1643653525500, 2417137537500, 0, 0, 0, 0],
   [5888147041350, 0, 0, 0, 0, 0, 0],
   [169199627625, 0, 0, 0, 0, 0, 0]]

theorem planer22 : Plane A 5.8 (-3.75) 0.3 2.46 29.2322 := by
  apply of_grid 2.08 pr22 30000000000000 (by norm_num) (by decide +kernel)
  intro x y
  simp only [pr22,HalfPlane.eval,Sign.read,Int.cast_ofNat,Int.cast_zero,cubic,energy,A]
  ring

theorem charger22 : Rate 0.3 2.46 29.2322 2 0.582705584 := by
  apply rate (r:=0.08543869252) (by norm_num) (by norm_num) (by norm_num)
  · apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  · norm_num [moment,U,F,E]
  · norm_num [moment,U,F,E]

private def pr23 : Sign.Grid :=
  [[258547690145537685023, 334626249845165787800, 877557621671020010000, 664822321577204000000, 326963416558500000000, 97509985500000000000, 12637375000000000000],
   [123472514951360441384, 347990169960259081600, 675445030487697760000, 343905393547360000000, 64911623940000000000, 0, 0],
   [163617489602148158964, 286122016373563524800, 166041243845774000000, 28784947719600000000, 5595829650000000000, 0, 0],
   [92383344879008424768, 46656436087590336000, 19161911387088000000, 0, 0, 0, 0],
   [17797821069712735440, 2124329141706480000, 825944456340000000, 0, 0, 0, 0],
   [1414149060367094400, 0, 0, 0, 0, 0, 0],
   [40636467251928000, 0, 0, 0, 0, 0, 0]]

theorem planer23 : Plane B 5.8 (-3.75) 0.18 2.63 60.6594 := by
  apply of_grid 2.33 pr23 10000000000000000000 (by norm_num) (by decide +kernel)
  intro x y
  simp only [pr23,HalfPlane.eval,Sign.read,Int.cast_ofNat,Int.cast_zero,cubic,energy,B,A]
  ring

theorem charger23 : Rate 0.18 2.63 60.6594 6 0.307582382 := by
  apply rate (r:=0.07208256868) (by norm_num) (by norm_num) (by norm_num)
  · apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  · norm_num [moment,U,F,E]
  · norm_num [moment,U,F,E]

end AppendixE.Laplace
