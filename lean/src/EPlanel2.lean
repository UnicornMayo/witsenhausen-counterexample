import EHeatTransfer
noncomputable section
namespace AppendixE.Laplace
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
private def pl22 : Sign.Grid :=
  [[1111954107936771017152, 156472445595732572800, 994750684479827840000, 123135527497064000000, 224004419688000000000, 30492334500000000000, 35789125000000000000],
   [1983294328307920523168, 307142833590532316800, 1252830913917323120000, 171125420600760000000, 301277148945000000000, 0, 0],
   [1819269179485198452384, 266080562920806943200, 951674258087466000000, 14752191431100000000, 25972168012500000000, 0, 0],
   [1078243753133099354184, 41395239243323844000, 145757884659591000000, 0, 0, 0, 0],
   [217102247770618695720, 1784277553591545000, 6282667442223750000, 0, 0, 0, 0],
   [17629416149577531450, 0, 0, 0, 0, 0, 0],
   [506592418091308375, 0, 0, 0, 0, 0, 0]]

theorem planel22 : Plane A 5.8 2.4 0.41 5.06 85.8939 := by
  apply of_grid 2.52 pl22 20000000000000000000 (by norm_num) (by decide +kernel)
  intro x y
  simp only [pl22,HalfPlane.eval,Sign.read,Int.cast_ofNat,Int.cast_zero,cubic,energy,A]
  ring

theorem chargel22 : Rate 0.41 5.06 85.8939 2 0.14669554 := by
  apply rate (r:=0.00635022379) (by norm_num) (by norm_num) (by norm_num)
  · apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  · norm_num [moment,U,F,E]
  · norm_num [moment,U,F,E]

private def pl23 : Sign.Grid :=
  [[240992894578632, 208051968795280, 470216043744400, 282925236064000, 146692886100000, 50844705000000, 9853625000000],
   [310179648828664, 346021667131040, 508752494705600, 252715402760000, 72010291500000, 0, 0],
   [322157502332916, 314942331866080, 218162974810000, 21354776100000, 6207783750000, 0, 0],
   [194321283066048, 50370234579600, 30244322430000, 0, 0, 0, 0],
   [39135068433090, 2242251490500, 1303634587500, 0, 0, 0, 0],
   [3175653855150, 0, 0, 0, 0, 0, 0],
   [91254421125, 0, 0, 0, 0, 0, 0]]

theorem planel23 : Plane B 5.8 2.4 0.3 4.62 94.5948 := by
  apply of_grid 2.6 pl23 5000000000000 (by norm_num) (by decide +kernel)
  intro x y
  simp only [pl23,HalfPlane.eval,Sign.read,Int.cast_ofNat,Int.cast_zero,cubic,energy,B,A]
  ring

theorem chargel23 : Rate 0.3 4.62 94.5948 6 0.072520588 := by
  apply rate (r:=0.00985788402) (by norm_num) (by norm_num) (by norm_num)
  · apply AppendixA.Finish.exp_upper <;> norm_num [AppendixA.Finish.trial]
  · norm_num [moment,U,F,E]
  · norm_num [moment,U,F,E]

end AppendixE.Laplace
