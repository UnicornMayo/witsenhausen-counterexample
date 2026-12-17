import EEndJetCheck
import EEndJetGeometry

noncomputable section
namespace AppendixE.End.Table.Test
open Jet
set_option maxRecDepth 16000
open AppendixE.End.Ref AppendixE.End.Ref.Mid
set_option maxHeartbeats 5000000

theorem n911708639224187_ok (t : ℝ) : n911708639224187.Good t 911708639224187 := by
  simpa only [Int.cast_ofNat] using good_unit 911708639224187 t

theorem n1514426121074662_ok (t : ℝ) : n1514426121074662.Good t 1514426121074662 := by
  simpa only [Int.cast_ofNat] using good_unit 1514426121074662 t

theorem n1273145805447142_ok (t : ℝ) : n1273145805447142.Good t 1273145805447142 := by
  simpa only [Int.cast_ofNat] using good_unit 1273145805447142 t

theorem n694699956516162_ok (t : ℝ) : n694699956516162.Good t 694699956516162 := by
  simpa only [Int.cast_ofNat] using good_unit 694699956516162 t

theorem n267930992657935_ok (t : ℝ) : n267930992657935.Good t 267930992657935 := by
  simpa only [Int.cast_ofNat] using good_unit 267930992657935 t

theorem n75357265902828_ok (t : ℝ) : n75357265902828.Good t 75357265902828 := by
  simpa only [Int.cast_ofNat] using good_unit 75357265902828 t

theorem n15457005203645_ok (t : ℝ) : n15457005203645.Good t 15457005203645 := by
  simpa only [Int.cast_ofNat] using good_unit 15457005203645 t

theorem n2240771490736_ok (t : ℝ) : n2240771490736.Good t 2240771490736 := by
  simpa only [Int.cast_ofNat] using good_unit 2240771490736 t

theorem n210663689512_ok (t : ℝ) : n210663689512.Good t 210663689512 := by
  simpa only [Int.cast_ofNat] using good_unit 210663689512 t

theorem n10000000000_ok (t : ℝ) : n10000000000.Good t 10000000000 := by
  simpa only [Int.cast_ofNat] using good_unit 10000000000 t

theorem n418608411126293_ok (t : ℝ) : n418608411126293.Good t 418608411126293 := by
  simpa only [Int.cast_ofNat] using good_unit 418608411126293 t

theorem n1138712317112382_ok (t : ℝ) : n1138712317112382.Good t 1138712317112382 := by
  simpa only [Int.cast_ofNat] using good_unit 1138712317112382 t

theorem n1448310565595276_ok (t : ℝ) : n1448310565595276.Good t 1448310565595276 := by
  simpa only [Int.cast_ofNat] using good_unit 1448310565595276 t

theorem n1138020373849040_ok (t : ℝ) : n1138020373849040.Good t 1138020373849040 := by
  simpa only [Int.cast_ofNat] using good_unit 1138020373849040 t

theorem n614243174776300_ok (t : ℝ) : n614243174776300.Good t 614243174776300 := by
  simpa only [Int.cast_ofNat] using good_unit 614243174776300 t

theorem n239138772763525_ok (t : ℝ) : n239138772763525.Good t 239138772763525 := by
  simpa only [Int.cast_ofNat] using good_unit 239138772763525 t

theorem n68433832485083_ok (t : ℝ) : n68433832485083.Good t 68433832485083 := by
  simpa only [Int.cast_ofNat] using good_unit 68433832485083 t

theorem n14329205998716_ok (t : ℝ) : n14329205998716.Good t 14329205998716 := by
  simpa only [Int.cast_ofNat] using good_unit 14329205998716 t

theorem n2124373277028_ok (t : ℝ) : n2124373277028.Good t 2124373277028 := by
  simpa only [Int.cast_ofNat] using good_unit 2124373277028 t

theorem n204663689512_ok (t : ℝ) : n204663689512.Good t 204663689512 := by
  simpa only [Int.cast_ofNat] using good_unit 204663689512 t

theorem n5_ok (t : ℝ) : n5.Good t 5 := by
  simpa only [Int.cast_ofNat] using good_unit 5 t

theorem n2_ok (t : ℝ) : n2.Good t 2 := by
  simpa only [Int.cast_ofNat] using good_unit 2 t

theorem n0p6_ok (t : ℝ) : n0p6.Good t 0.6 := by
  convert Jet.Good.decimal 60000000 t using 1; norm_num

theorem n25_ok (t : ℝ) : n25.Good t 25 := by
  simpa only [Int.cast_ofNat] using good_unit 25 t

theorem n0p04_ok (t : ℝ) : n0p04.Good t 0.04 := by
  convert Jet.Good.decimal 4000000 t using 1; norm_num

theorem n4_ok (t : ℝ) : n4.Good t 4 := by
  simpa only [Int.cast_ofNat] using good_unit 4 t

theorem n0p964_ok (t : ℝ) : n0p964.Good t 0.964 := by
  convert Jet.Good.decimal 96400000 t using 1; norm_num

theorem n52_ok (t : ℝ) : n52.Good t 52 := by
  simpa only [Int.cast_ofNat] using good_unit 52 t

theorem n27_ok (t : ℝ) : n27.Good t 27 := by
  simpa only [Int.cast_ofNat] using good_unit 27 t

theorem n36_ok (t : ℝ) : n36.Good t 36 := by
  simpa only [Int.cast_ofNat] using good_unit 36 t

theorem n1_ok (t : ℝ) : n1.Good t 1 := by
  simpa only [Int.cast_one] using good_unit 1 t

theorem n1p254_ok (t : ℝ) : n1p254.Good t 1.254 := by
  convert Jet.Good.decimal 125400000 t using 1; norm_num

theorem n0p126_ok (t : ℝ) : n0p126.Good t 0.126 := by
  convert Jet.Good.decimal 12600000 t using 1; norm_num

theorem n0p076_ok (t : ℝ) : n0p076.Good t 0.076 := by
  convert Jet.Good.decimal 7600000 t using 1; norm_num

theorem n6_ok (t : ℝ) : n6.Good t 6 := by
  simpa only [Int.cast_ofNat] using good_unit 6 t

theorem n0p036_ok (t : ℝ) : n0p036.Good t 0.036 := by
  convert Jet.Good.decimal 3600000 t using 1; norm_num

theorem n8_ok (t : ℝ) : n8.Good t 8 := by
  simpa only [Int.cast_ofNat] using good_unit 8 t

theorem n0p0002_ok (t : ℝ) : n0p0002.Good t 0.0002 := by
  convert Jet.Good.decimal 20000 t using 1; norm_num

theorem n0p32_ok (t : ℝ) : n0p32.Good t 0.32 := by
  convert Jet.Good.decimal 32000000 t using 1; norm_num

theorem n0p153_ok (t : ℝ) : n0p153.Good t 0.153 := by
  convert Jet.Good.decimal 15300000 t using 1; norm_num

theorem n4p81_ok (t : ℝ) : n4p81.Good t 4.81 := by
  convert Jet.Good.decimal 481000000 t using 1; norm_num

theorem n0p16_ok (t : ℝ) : n0p16.Good t 0.16 := by
  convert Jet.Good.decimal 16000000 t using 1; norm_num

theorem n0p278_ok (t : ℝ) : n0p278.Good t 0.278 := by
  convert Jet.Good.decimal 27800000 t using 1; norm_num

theorem n0p08_ok (t : ℝ) : n0p08.Good t 0.08 := by
  convert Jet.Good.decimal 8000000 t using 1; norm_num

theorem n0p00078_ok (t : ℝ) : n0p00078.Good t 0.00078 := by
  convert Jet.Good.decimal 78000 t using 1; norm_num

theorem n0p16691_ok (t : ℝ) : n0p16691.Good t 0.16691 := by
  convert Jet.Good.decimal 16691000 t using 1; norm_num

theorem n5p145_ok (t : ℝ) : n5p145.Good t 5.145 := by
  convert Jet.Good.decimal 514500000 t using 1; norm_num

theorem n0p052_ok (t : ℝ) : n0p052.Good t 0.052 := by
  convert Jet.Good.decimal 5200000 t using 1; norm_num

theorem n0p277_ok (t : ℝ) : n0p277.Good t 0.277 := by
  convert Jet.Good.decimal 27700000 t using 1; norm_num

theorem n0p0008_ok (t : ℝ) : n0p0008.Good t 0.0008 := by
  convert Jet.Good.decimal 80000 t using 1; norm_num

theorem n7p93_ok (t : ℝ) : n7p93.Good t 7.93 := by
  convert Jet.Good.decimal 793000000 t using 1; norm_num

theorem n2p125_ok (t : ℝ) : n2p125.Good t 2.125 := by
  convert Jet.Good.decimal 212500000 t using 1; norm_num

theorem n0p17_ok (t : ℝ) : n0p17.Good t 0.17 := by
  convert Jet.Good.decimal 17000000 t using 1; norm_num

theorem n0p000036_ok (t : ℝ) : n0p000036.Good t 0.000036 := by
  convert Jet.Good.decimal 3600 t using 1; norm_num

theorem n0p021_ok (t : ℝ) : n0p021.Good t 0.021 := by
  convert Jet.Good.decimal 2100000 t using 1; norm_num

theorem n7p30_ok (t : ℝ) : n7p30.Good t 7.30 := by
  convert Jet.Good.decimal 730000000 t using 1; norm_num

theorem n0p0001_ok (t : ℝ) : n0p0001.Good t 0.0001 := by
  convert Jet.Good.decimal 10000 t using 1; norm_num

theorem n0p085_ok (t : ℝ) : n0p085.Good t 0.085 := by
  convert Jet.Good.decimal 8500000 t using 1; norm_num

theorem n0p48_ok (t : ℝ) : n0p48.Good t 0.48 := by
  convert Jet.Good.decimal 48000000 t using 1; norm_num

theorem n1p44_ok (t : ℝ) : n1p44.Good t 1.44 := by
  convert Jet.Good.decimal 144000000 t using 1; norm_num

theorem n0p01312_ok (t : ℝ) : n0p01312.Good t 0.01312 := by
  convert Jet.Good.decimal 1312000 t using 1; norm_num

theorem n4p2_ok (t : ℝ) : n4p2.Good t 4.2 := by
  convert Jet.Good.decimal 420000000 t using 1; norm_num

theorem n0p14_ok (t : ℝ) : n0p14.Good t 0.14 := by
  convert Jet.Good.decimal 14000000 t using 1; norm_num

theorem n100_ok (t : ℝ) : n100.Good t 100 := by
  simpa only [Int.cast_ofNat] using good_unit 100 t

theorem n23_ok (t : ℝ) : n23.Good t 23 := by
  simpa only [Int.cast_ofNat] using good_unit 23 t

theorem n0p00144_ok (t : ℝ) : n0p00144.Good t 0.00144 := by
  convert Jet.Good.decimal 144000 t using 1; norm_num

theorem n0p0003_ok (t : ℝ) : n0p0003.Good t 0.0003 := by
  convert Jet.Good.decimal 30000 t using 1; norm_num

theorem n1p46_ok (t : ℝ) : n1p46.Good t 1.46 := by
  convert Jet.Good.decimal 146000000 t using 1; norm_num

theorem n1000000_ok (t : ℝ) : n1000000.Good t 1000000 := by
  simpa only [Int.cast_ofNat] using good_unit 1000000 t

theorem n0p022_ok (t : ℝ) : n0p022.Good t 0.022 := by
  convert Jet.Good.decimal 2200000 t using 1; norm_num

theorem n0p030_ok (t : ℝ) : n0p030.Good t 0.030 := by
  convert Jet.Good.decimal 3000000 t using 1; norm_num

theorem n0p004_ok (t : ℝ) : n0p004.Good t 0.004 := by
  convert Jet.Good.decimal 400000 t using 1; norm_num
end AppendixE.End.Table.Test
