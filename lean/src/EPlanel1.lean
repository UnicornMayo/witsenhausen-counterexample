import EHeatTransfer
noncomputable section
namespace AppendixE.Laplace
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
private def pl12 : Sign.Grid :=
  [[125869234900706813248, 13598323054414819200, 1346892460219167360000, 139976138716216000000, 254692686072000000000, 34883755500000000000, 40943375000000000000],
   [1446198529660599152352, 281906967695726947200, 1461556329078515280000, 195770426566440000000, 344666243955000000000, 0, 0],
   [1910187394941273824736, 297503183165361040800, 1087971088659774000000, 16876760910900000000, 29712607237500000000, 0, 0],
   [1222415773545214075096, 47356866186421836000, 166749528825429000000, 0, 0, 0, 0],
   [248276708458757746680, 2041244232173355000, 7187479690751250000, 0, 0, 0, 0],
   [20168355511435637550, 0, 0, 0, 0, 0, 0],
   [579550445730909125, 0, 0, 0, 0, 0, 0]]

theorem planel12 : Plane A 5.8 (-0.64) 0.41 3.82 32.7547 := by
  apply of_grid 2.52 pl12 60000000000000000000 (by norm_num) (by decide +kernel)
  intro x y
  simp only [pl12,HalfPlane.eval,Sign.read,Int.cast_ofNat,Int.cast_zero,cubic,energy,A]
  ring

theorem chargel12 : Rate 0.41 3.82 32.7547 2 0.193215746 := by
  apply rate (r:=0.02193319913) (by norm_num) (by norm_num) (by norm_num)
  · apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  · norm_num [moment,U,F,E]
  · norm_num [moment,U,F,E]

private def pl13 : Sign.Grid :=
  [[8858000000000, 9214040000000, 528906237200000, 312451134664000, 147113868600000, 51031755000000, 9889875000000],
   [44089652000000, 196453420720000, 517119796909600, 258626710360000, 72275206500000, 0, 0],
   [243689776068000, 286554007418480, 218417557940000, 21433337100000, 6230621250000, 0, 0],
   [186219844723608, 48911609175600, 30355586730000, 0, 0, 0, 0],
   [38959965562140, 2250500395500, 1308430462500, 0, 0, 0, 0],
   [3187336606650, 0, 0, 0, 0, 0, 0],
   [91590132375, 0, 0, 0, 0, 0, 0]]

theorem planel13 : Plane B 5.8 (-0.64) 0.3 3.71 47.4714 := by
  apply of_grid 2.6 pl13 10000000000000 (by norm_num) (by decide +kernel)
  intro x y
  simp only [pl13,HalfPlane.eval,Sign.read,Int.cast_ofNat,Int.cast_zero,cubic,energy,B,A]
  ring

theorem chargel13 : Rate 0.3 3.71 47.4714 6 0.090387073 := by
  apply rate (r:=0.02448289916) (by norm_num) (by norm_num) (by norm_num)
  · apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  · norm_num [moment,U,F,E]
  · norm_num [moment,U,F,E]

end AppendixE.Laplace
