import EEndJetNumbers

/-! Executable scalar comparison formulas. The six guessed jets per cell
are all independently bounded by the implicit residual checks. -/
namespace AppendixE.End.Table.Test
open Jet
set_option maxRecDepth 16000

abbrev n911708639224187 : Jet := Jet.unit 911708639224187
abbrev n1514426121074662 : Jet := Jet.unit 1514426121074662
abbrev n1273145805447142 : Jet := Jet.unit 1273145805447142
abbrev n694699956516162 : Jet := Jet.unit 694699956516162
abbrev n267930992657935 : Jet := Jet.unit 267930992657935
abbrev n75357265902828 : Jet := Jet.unit 75357265902828
abbrev n15457005203645 : Jet := Jet.unit 15457005203645
abbrev n2240771490736 : Jet := Jet.unit 2240771490736
abbrev n210663689512 : Jet := Jet.unit 210663689512
abbrev n10000000000 : Jet := Jet.unit 10000000000
abbrev n418608411126293 : Jet := Jet.unit 418608411126293
abbrev n1138712317112382 : Jet := Jet.unit 1138712317112382
abbrev n1448310565595276 : Jet := Jet.unit 1448310565595276
abbrev n1138020373849040 : Jet := Jet.unit 1138020373849040
abbrev n614243174776300 : Jet := Jet.unit 614243174776300
abbrev n239138772763525 : Jet := Jet.unit 239138772763525
abbrev n68433832485083 : Jet := Jet.unit 68433832485083
abbrev n14329205998716 : Jet := Jet.unit 14329205998716
abbrev n2124373277028 : Jet := Jet.unit 2124373277028
abbrev n204663689512 : Jet := Jet.unit 204663689512
abbrev n5 : Jet := Jet.unit 5
abbrev n2 : Jet := Jet.unit 2
abbrev n0p6 : Jet := Jet.decimal 60000000
abbrev n25 : Jet := Jet.unit 25
abbrev n0p04 : Jet := Jet.decimal 4000000
abbrev n4 : Jet := Jet.unit 4
abbrev n0p964 : Jet := Jet.decimal 96400000
abbrev n52 : Jet := Jet.unit 52
abbrev n27 : Jet := Jet.unit 27
abbrev n36 : Jet := Jet.unit 36
abbrev n1 : Jet := Jet.unit 1
abbrev n1p254 : Jet := Jet.decimal 125400000
abbrev n0p126 : Jet := Jet.decimal 12600000
abbrev n0p076 : Jet := Jet.decimal 7600000
abbrev n6 : Jet := Jet.unit 6
abbrev n0p036 : Jet := Jet.decimal 3600000
abbrev n8 : Jet := Jet.unit 8
abbrev n0p0002 : Jet := Jet.decimal 20000
abbrev n0p32 : Jet := Jet.decimal 32000000
abbrev n0p153 : Jet := Jet.decimal 15300000
abbrev n4p81 : Jet := Jet.decimal 481000000
abbrev n0p16 : Jet := Jet.decimal 16000000
abbrev n0p278 : Jet := Jet.decimal 27800000
abbrev n0p08 : Jet := Jet.decimal 8000000
abbrev n0p00078 : Jet := Jet.decimal 78000
abbrev n0p16691 : Jet := Jet.decimal 16691000
abbrev n5p145 : Jet := Jet.decimal 514500000
abbrev n0p052 : Jet := Jet.decimal 5200000
abbrev n0p277 : Jet := Jet.decimal 27700000
abbrev n0p0008 : Jet := Jet.decimal 80000
abbrev n7p93 : Jet := Jet.decimal 793000000
abbrev n2p125 : Jet := Jet.decimal 212500000
abbrev n0p17 : Jet := Jet.decimal 17000000
abbrev n0p000036 : Jet := Jet.decimal 3600
abbrev n0p021 : Jet := Jet.decimal 2100000
abbrev n7p30 : Jet := Jet.decimal 730000000
abbrev n0p0001 : Jet := Jet.decimal 10000
abbrev n0p085 : Jet := Jet.decimal 8500000
abbrev n0p48 : Jet := Jet.decimal 48000000
abbrev n1p44 : Jet := Jet.decimal 144000000
abbrev n0p01312 : Jet := Jet.decimal 1312000
abbrev n4p2 : Jet := Jet.decimal 420000000
abbrev n0p14 : Jet := Jet.decimal 14000000
abbrev n100 : Jet := Jet.unit 100
abbrev n23 : Jet := Jet.unit 23
abbrev n0p00144 : Jet := Jet.decimal 144000
abbrev n0p0003 : Jet := Jet.decimal 30000
abbrev n1p46 : Jet := Jet.decimal 146000000
abbrev n1000000 : Jet := Jet.unit 1000000
abbrev n0p022 : Jet := Jet.decimal 2200000
abbrev n0p030 : Jet := Jet.decimal 3000000
abbrev n0p004 : Jet := Jet.decimal 400000

def pPoly (t0 : Jet) : Jet :=
  (Jet.add n911708639224187 (Jet.mul t0 (Jet.add n1514426121074662 (Jet.mul t0 (Jet.add n1273145805447142 (Jet.mul t0 (Jet.add n694699956516162 (Jet.mul t0 (Jet.add n267930992657935 (Jet.mul t0 (Jet.add n75357265902828 (Jet.mul t0 (Jet.add n15457005203645 (Jet.mul t0 (Jet.add n2240771490736 (Jet.mul t0 (Jet.add n210663689512 (Jet.mul t0 n10000000000))))))))))))))))))

def qPoly (t0 : Jet) : Jet :=
  (Jet.add n418608411126293 (Jet.mul t0 (Jet.add n1138712317112382 (Jet.mul t0 (Jet.add n1448310565595276 (Jet.mul t0 (Jet.add n1138020373849040 (Jet.mul t0 (Jet.add n614243174776300 (Jet.mul t0 (Jet.add n239138772763525 (Jet.mul t0 (Jet.add n68433832485083 (Jet.mul t0 (Jet.add n14329205998716 (Jet.mul t0 (Jet.add n2124373277028 (Jet.mul t0 (Jet.add n204663689512 (Jet.mul t0 n10000000000))))))))))))))))))))

def pdf (z : Jet) : Jet :=
  (Jet.div (Jet.mul phi0 (Jet.exp (Jet.div (Jet.neg (Jet.sq (Jet.div z n5))) n2))) n5)

def primitive (z : Jet) : Jet :=
  (Jet.mul (Jet.mul n5 (pdf z)) (Jet.div (pPoly (Jet.add (Jet.div z n5) n0p6)) (qPoly (Jet.add (Jet.div z n5) n0p6))))

def surv (z : Jet) : Jet :=
  (Jet.widen z (primitive z))

def mass (z : Jet) : Jet :=
  (Jet.sub (surv (Jet.left z)) (surv (Jet.right z)))

def mean (z : Jet) : Jet :=
  (Jet.div (Jet.mul n25 (Jet.sub (pdf (Jet.left z)) (pdf (Jet.right z)))) (mass z))

def varX (z : Jet) : Jet :=
  (Jet.sub (Jet.add n25 (Jet.div (Jet.mul n25 (Jet.sub (Jet.mul (Jet.left z) (pdf (Jet.left z))) (Jet.mul (Jet.right z) (pdf (Jet.right z))))) (mass z))) (Jet.sq (mean z)))

def ray (z : Jet) (q : Jet) : Jet :=
  (Jet.mul n0p04 (Jet.add (Jet.mul (Jet.add n25 (Jet.sq q)) (surv z)) (Jet.mul (Jet.mul n25 (Jet.sub z (Jet.mul n2 q))) (pdf z))))

def firstX (z : Jet) : Jet :=
  (Jet.sub (Jet.mul n25 (pdf z)) (Jet.mul z (surv z)))

def ratioR (z : Jet) (y : Jet) (gg : Guess) : Jet :=
  (Jet.log (Jet.div (mass z) (mass y)) gg)

def ratioL (z : Jet) (b : Jet) (gn : Guess) : Jet :=
  (Jet.log (Jet.div (mass z) (mass (Jet.neg b))) gn)

def tiltR (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.div (Jet.neg ell) (Jet.sub y z))

def tiltL (z : Jet) (b : Jet) (elln : Jet) : Jet :=
  (Jet.div (Jet.neg elln) (Jet.sub b (Jet.neg z)))

def pivotR (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.sub (Jet.div (Jet.sub y z) n2) (tiltR z y ell))

def pivotL (z : Jet) (b : Jet) (elln : Jet) : Jet :=
  (Jet.sub (Jet.div (Jet.sub b (Jet.neg z)) n2) (tiltL z b elln))

def weightR (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.mul phi0 (Jet.exp (Jet.div (Jet.neg (Jet.sq (pivotR z y ell))) n2)))

def weightL (z : Jet) (b : Jet) (elln : Jet) : Jet :=
  (Jet.mul phi0 (Jet.exp (Jet.div (Jet.neg (Jet.sq (pivotL z b elln))) n2)))

def chiX (z : Jet) (q : Jet) : Jet :=
  (Jet.add (Jet.sub pi0 (Jet.div (Jet.mul (Jet.mul (Jet.mul n4 n0p964) q) (Jet.div n52 n27)) (Jet.sq z))) (Jet.div (Jet.mul n36 (Jet.sq q)) (Jet.pow4 z)))

def capX (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.mul (weightR z y ell) (chiX (Jet.div (Jet.sub y z) n2) (Jet.div (Jet.sub n1 (Jet.sq (tiltR z y ell))) n2)))

def lowerX (z : Jet) (b : Jet) (elln : Jet) : Jet :=
  (Jet.mul (Jet.mul (weightL z b elln) (Jet.sub pi0 (Jet.div n4 (Jet.sq (Jet.div (Jet.sub b (Jet.neg z)) n2))))) (Jet.div (Jet.sub b (Jet.neg z)) n2))

def upperX (z : Jet) (b : Jet) (elln : Jet) : Jet :=
  (Jet.mul (Jet.mul n1p254 (Jet.exp (Jet.div (Jet.neg (Jet.sq (pivotL z b elln))) n2))) (Jet.sub (Jet.sub b (Jet.neg z)) (pivotL z b elln)))

def pairX (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.mul (Jet.mul (mass z) (Jet.sub y z)) (capX z y ell))

def aX (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.div (Jet.mul (Jet.mul n0p126 (Jet.cube (Jet.sub y z))) (capX z y ell)) n2)

def bX (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.div (Jet.mul (Jet.mul n0p076 (Jet.pow4 (Jet.sub y z))) (capX z y ell)) n6)

def atomX (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.div (Jet.mul (Jet.sub y z) (capX z y ell)) n2)

def uX (z : Jet) : Jet :=
  (Jet.mul (Jet.sq n0p036) (varX z))

def costX (z : Jet) (q : Jet) : Jet :=
  (Jet.mul (Jet.add (Jet.add n1 (Jet.mul n4 z)) (Jet.mul n8 q)) z)

def feeX (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.bigger n0p0002 (Jet.add (Jet.add (atomX z y ell) (Jet.mul n0p32 (Jet.sq (uX z)))) (Jet.mul (Jet.add (costX (aX z y ell) (uX z)) (Jet.mul n0p153 (bX z y ell))) (Jet.sq n0p153))))

def epsX (z : Jet) (q : Jet) : Jet :=
  (Jet.div (Jet.mul (pdf (Jet.sub z n4p81)) (Jet.sq q)) n0p16)

def errorX (z : Jet) (y : Jet) (ell : Jet) : Jet :=
  (Jet.add (Jet.mul (mass z) (Jet.mul (uX z) (Jet.add (costX (aX z y ell) (uX z)) (Jet.mul n0p278 (bX z y ell))))) (epsX z (feeX z y ell)))

def laterX (z : Jet) (y : Jet) : Jet :=
  (Jet.sqrt (Jet.mul (Jet.mul (Jet.mul (Jet.mul (Jet.sq (Jet.sub y z)) (Jet.div pi0 n2)) (Jet.exp (Jet.div (Jet.neg (Jet.sq (Jet.sub y z))) n4))) (mass z)) (mass y)))

def saveX (z : Jet) (y : Jet) : Jet :=
  (Jet.mul (Jet.mul n0p08 (Jet.sub y z)) (Jet.add (firstX (Jet.right z)) (Jet.mul (Jet.sub (Jet.radius z) (Jet.div (Jet.sub y z) n2)) (surv (Jet.right z)))))

def save2X (z : Jet) : Jet :=
  (Jet.mul (Jet.mul n0p00078 (mass z)) (varX z))

def totalX (z : Jet) (y : Jet) (u : Jet) (a : Jet) (ell : Jet) : Jet :=
  (Jet.sub (Jet.sub (Jet.add (Jet.add (Jet.add (Jet.add (Jet.add (ray (Jet.right z) y) (pairX z y ell)) (laterX y u)) (laterX u a)) (Jet.mul n0p16691 (surv (Jet.right a)))) (errorX z y ell)) (saveX y u)) (save2X y))

def hX (z : Jet) : Jet :=
  (Jet.add (Jet.add (Jet.add z n5p145) (Jet.mul n0p052 z)) (Jet.mul (Jet.add n0p277 (Jet.mul n0p0008 z)) (Jet.sub (Jet.right z) z)))

def wX (z : Jet) : Jet :=
  (Jet.sub (Jet.add z n7p93) (hX z))

def cutX (z : Jet) : Jet :=
  (Jet.sub (Jet.div (Jet.add (Jet.add z n7p93) (hX z)) n2) (Jet.div n2p125 (wX z)))

def creditX (z : Jet) : Jet :=
  (Jet.sub (Jet.sub (Jet.add (Jet.mul (Jet.sub n0p17 n0p000036) (surv (Jet.right z))) (ray (Jet.right z) (hX z))) (Jet.mul (Jet.mul n0p08 (wX z)) (firstX (cutX z)))) (ray (Jet.add z n7p93) (Jet.add z n7p93)))

def debitX (z : Jet) : Jet :=
  (Jet.add (Jet.add n0p021 (Jet.mul n0p0008 (Jet.sub z n7p30))) (Jet.mul n0p0001 (Jet.sq (Jet.sub z n7p30))))

def corrX (z : Jet) : Jet :=
  (Jet.mul (Jet.mul n0p08 (Jet.add n0p277 (Jet.mul n0p0008 z))) (Jet.div (Jet.sub (Jet.mul (hX z) (Jet.sub (surv (Jet.right z)) (surv (cutX z)))) (Jet.mul n25 (Jet.sub (pdf (Jet.right z)) (pdf (cutX z))))) (pdf (Jet.right z))))

def derivX (z : Jet) : Jet :=
  (Jet.add (Jet.sub (Jet.add (Jet.neg n0p17) n0p000036) (Jet.mul n0p04 (Jet.sq (Jet.sub (hX z) (Jet.right z))))) (corrX z))

def testX (z : Jet) (q : Jet) (m : Jet) : Jet :=
  (Jet.add (Jet.sub (Jet.sub (Jet.mul n0p04 (Jet.sq (Jet.sub (Jet.right z) z))) (Jet.mul q (Jet.sq (Jet.add (Jet.sub (Jet.right z) z) (Jet.mul m z))))) (Jet.mul n0p085 (Jet.sub (Jet.right z) (Jet.right z)))) (derivX z))

def errX (z : Jet) : Jet :=
  (Jet.add (Jet.add (Jet.mul n0p036 (Jet.sq z)) (Jet.mul n0p48 (Jet.cube z))) (Jet.sq (Jet.add (Jet.mul n1p44 (Jet.sq z)) (Jet.mul n0p01312 z))))

def sizeX (z : Jet) : Jet :=
  (Jet.mul n0p036 (Jet.add n4p2 (Jet.mul n0p14 z)))

def netX (z : Jet) (y : Jet) (u : Jet) (a : Jet) (ell : Jet) : Jet :=
  (Jet.sub (Jet.sub (creditX z) (totalX z y u a ell)) (Jet.div (Jet.mul (Jet.mul (pdf (Jet.right z)) (Jet.sq (debitX z))) n100) n23))

def downX (z : Jet) (b : Jet) (elln : Jet) : Jet :=
  (Jet.sub (Jet.add (testX z n0p00144 n0p14) (lowerX z b elln)) (errX (sizeX z)))

def upX (z : Jet) (b : Jet) (elln : Jet) : Jet :=
  (Jet.add (Jet.add (testX z n0p0008 n0p08) (upperX z b elln)) n0p0003)

def targetX (_z : Jet) : Jet :=
  (Jet.div (Jet.neg n1p46) n1000000)

structure Chart where
  y : Guess
  u : Guess
  a : Guess
  b : Guess
  l : Guess
  r : Guess

def passes (lo hi : Int) (g : Chart) : Bool :=
  let z := zone lo hi
  let y := z.next g.y
  let u := y.next g.u
  let a := u.next g.a
  let b := z.neg.next g.b
  let ell := ratioR z y g.l
  let elln := ratioL z b g.r
  (aX z y ell).check n0p022 &&
  (bX z y ell).check n0p030 &&
  (uX z).check n0p004 &&
  (debitX z).neg.check (downX z b elln) &&
  (upX z b elln).check (debitX z) &&
  (targetX z).check (netX z y u a ell)

end AppendixE.End.Table.Test
