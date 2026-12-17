import KernelSegments
import Packed

/-! Every source entry is reduced by the kernel over small disjoint
ranges. The partition affects only the peak proof checking memory. -/
namespace SourceKernel
set_option maxRecDepth 8000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem block_0_0 : every (price Packed.get 0) 0 32 = true := by decide +kernel
private theorem block_0_32 : every (price Packed.get 0) 32 32 = true := by decide +kernel
private theorem block_0_64 : every (price Packed.get 0) 64 32 = true := by decide +kernel
private theorem block_0_96 : every (price Packed.get 0) 96 32 = true := by decide +kernel
private theorem block_0_128 : every (price Packed.get 0) 128 32 = true := by decide +kernel
private theorem block_0_160 : every (price Packed.get 0) 160 32 = true := by decide +kernel
private theorem block_0_192 : every (price Packed.get 0) 192 32 = true := by decide +kernel
private theorem block_0_224 : every (price Packed.get 0) 224 32 = true := by decide +kernel
private theorem block_0_256 : every (price Packed.get 0) 256 32 = true := by decide +kernel
private theorem block_0_288 : every (price Packed.get 0) 288 32 = true := by decide +kernel
private theorem block_0_320 : every (price Packed.get 0) 320 32 = true := by decide +kernel
private theorem block_0_352 : every (price Packed.get 0) 352 32 = true := by decide +kernel
private theorem block_0_384 : every (price Packed.get 0) 384 32 = true := by decide +kernel
private theorem block_0_416 : every (price Packed.get 0) 416 32 = true := by decide +kernel
private theorem block_0_448 : every (price Packed.get 0) 448 32 = true := by decide +kernel
private theorem block_0_480 : every (price Packed.get 0) 480 32 = true := by decide +kernel
private theorem block_0_512 : every (price Packed.get 0) 512 32 = true := by decide +kernel
private theorem block_0_544 : every (price Packed.get 0) 544 32 = true := by decide +kernel
private theorem block_0_576 : every (price Packed.get 0) 576 32 = true := by decide +kernel
private theorem block_0_608 : every (price Packed.get 0) 608 32 = true := by decide +kernel
private theorem block_0_640 : every (price Packed.get 0) 640 32 = true := by decide +kernel
private theorem block_0_672 : every (price Packed.get 0) 672 32 = true := by decide +kernel
private theorem block_0_704 : every (price Packed.get 0) 704 32 = true := by decide +kernel
private theorem block_0_736 : every (price Packed.get 0) 736 32 = true := by decide +kernel
private theorem block_0_768 : every (price Packed.get 0) 768 32 = true := by decide +kernel
private theorem block_0_800 : every (price Packed.get 0) 800 32 = true := by decide +kernel
private theorem block_0_832 : every (price Packed.get 0) 832 32 = true := by decide +kernel
private theorem block_0_864 : every (price Packed.get 0) 864 32 = true := by decide +kernel
private theorem block_0_896 : every (price Packed.get 0) 896 32 = true := by decide +kernel
private theorem block_0_928 : every (price Packed.get 0) 928 32 = true := by decide +kernel
private theorem block_0_960 : every (price Packed.get 0) 960 32 = true := by decide +kernel
private theorem block_0_992 : every (price Packed.get 0) 992 32 = true := by decide +kernel
private theorem block_0_1024 : every (price Packed.get 0) 1024 32 = true := by decide +kernel
private theorem block_0_1056 : every (price Packed.get 0) 1056 32 = true := by decide +kernel
private theorem block_0_1088 : every (price Packed.get 0) 1088 32 = true := by decide +kernel
private theorem block_0_1120 : every (price Packed.get 0) 1120 32 = true := by decide +kernel
private theorem block_0_1152 : every (price Packed.get 0) 1152 32 = true := by decide +kernel
private theorem block_0_1184 : every (price Packed.get 0) 1184 32 = true := by decide +kernel
private theorem block_0_1216 : every (price Packed.get 0) 1216 32 = true := by decide +kernel
private theorem block_0_1248 : every (price Packed.get 0) 1248 32 = true := by decide +kernel
private theorem block_0_1280 : every (price Packed.get 0) 1280 32 = true := by decide +kernel
private theorem block_0_1312 : every (price Packed.get 0) 1312 32 = true := by decide +kernel
private theorem block_0_1344 : every (price Packed.get 0) 1344 32 = true := by decide +kernel
private theorem block_0_1376 : every (price Packed.get 0) 1376 32 = true := by decide +kernel
private theorem block_0_1408 : every (price Packed.get 0) 1408 32 = true := by decide +kernel
private theorem block_0_1440 : every (price Packed.get 0) 1440 32 = true := by decide +kernel
private theorem block_0_1472 : every (price Packed.get 0) 1472 32 = true := by decide +kernel
private theorem block_0_1504 : every (price Packed.get 0) 1504 32 = true := by decide +kernel
private theorem block_0_1536 : every (price Packed.get 0) 1536 32 = true := by decide +kernel
private theorem block_0_1568 : every (price Packed.get 0) 1568 32 = true := by decide +kernel
private theorem block_0_1600 : every (price Packed.get 0) 1600 1 = true := by decide +kernel
private theorem row0 : Priced Packed.get 0 :=
  (join (a:=0) (n:=800) (m:=801) (join (a:=0) (n:=384) (m:=416) (join (a:=0) (n:=192) (m:=192) (join (a:=0) (n:=96) (m:=96) (join (a:=0) (n:=32) (m:=64) (run block_0_0) (join (a:=32) (n:=32) (m:=32) (run block_0_32) (run block_0_64))) (join (a:=96) (n:=32) (m:=64) (run block_0_96) (join (a:=128) (n:=32) (m:=32) (run block_0_128) (run block_0_160)))) (join (a:=192) (n:=96) (m:=96) (join (a:=192) (n:=32) (m:=64) (run block_0_192) (join (a:=224) (n:=32) (m:=32) (run block_0_224) (run block_0_256))) (join (a:=288) (n:=32) (m:=64) (run block_0_288) (join (a:=320) (n:=32) (m:=32) (run block_0_320) (run block_0_352))))) (join (a:=384) (n:=192) (m:=224) (join (a:=384) (n:=96) (m:=96) (join (a:=384) (n:=32) (m:=64) (run block_0_384) (join (a:=416) (n:=32) (m:=32) (run block_0_416) (run block_0_448))) (join (a:=480) (n:=32) (m:=64) (run block_0_480) (join (a:=512) (n:=32) (m:=32) (run block_0_512) (run block_0_544)))) (join (a:=576) (n:=96) (m:=128) (join (a:=576) (n:=32) (m:=64) (run block_0_576) (join (a:=608) (n:=32) (m:=32) (run block_0_608) (run block_0_640))) (join (a:=672) (n:=64) (m:=64) (join (a:=672) (n:=32) (m:=32) (run block_0_672) (run block_0_704)) (join (a:=736) (n:=32) (m:=32) (run block_0_736) (run block_0_768)))))) (join (a:=800) (n:=416) (m:=385) (join (a:=800) (n:=192) (m:=224) (join (a:=800) (n:=96) (m:=96) (join (a:=800) (n:=32) (m:=64) (run block_0_800) (join (a:=832) (n:=32) (m:=32) (run block_0_832) (run block_0_864))) (join (a:=896) (n:=32) (m:=64) (run block_0_896) (join (a:=928) (n:=32) (m:=32) (run block_0_928) (run block_0_960)))) (join (a:=992) (n:=96) (m:=128) (join (a:=992) (n:=32) (m:=64) (run block_0_992) (join (a:=1024) (n:=32) (m:=32) (run block_0_1024) (run block_0_1056))) (join (a:=1088) (n:=64) (m:=64) (join (a:=1088) (n:=32) (m:=32) (run block_0_1088) (run block_0_1120)) (join (a:=1152) (n:=32) (m:=32) (run block_0_1152) (run block_0_1184))))) (join (a:=1216) (n:=192) (m:=193) (join (a:=1216) (n:=96) (m:=96) (join (a:=1216) (n:=32) (m:=64) (run block_0_1216) (join (a:=1248) (n:=32) (m:=32) (run block_0_1248) (run block_0_1280))) (join (a:=1312) (n:=32) (m:=64) (run block_0_1312) (join (a:=1344) (n:=32) (m:=32) (run block_0_1344) (run block_0_1376)))) (join (a:=1408) (n:=96) (m:=97) (join (a:=1408) (n:=32) (m:=64) (run block_0_1408) (join (a:=1440) (n:=32) (m:=32) (run block_0_1440) (run block_0_1472))) (join (a:=1504) (n:=64) (m:=33) (join (a:=1504) (n:=32) (m:=32) (run block_0_1504) (run block_0_1536)) (join (a:=1568) (n:=32) (m:=1) (run block_0_1568) (run block_0_1600)))))))

private theorem block_1_0 : every (price Packed.get 1) 0 128 = true := by decide +kernel
private theorem block_1_128 : every (price Packed.get 1) 128 128 = true := by decide +kernel
private theorem block_1_256 : every (price Packed.get 1) 256 128 = true := by decide +kernel
private theorem block_1_384 : every (price Packed.get 1) 384 97 = true := by decide +kernel
private theorem row1 : Priced Packed.get 1 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_1_0) (run block_1_128)) (join (a:=256) (n:=128) (m:=97) (run block_1_256) (run block_1_384)))

private theorem block_2_0 : every (price Packed.get 2) 0 128 = true := by decide +kernel
private theorem block_2_128 : every (price Packed.get 2) 128 128 = true := by decide +kernel
private theorem block_2_256 : every (price Packed.get 2) 256 128 = true := by decide +kernel
private theorem block_2_384 : every (price Packed.get 2) 384 97 = true := by decide +kernel
private theorem row2 : Priced Packed.get 2 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_2_0) (run block_2_128)) (join (a:=256) (n:=128) (m:=97) (run block_2_256) (run block_2_384)))

private theorem block_3_0 : every (price Packed.get 3) 0 128 = true := by decide +kernel
private theorem block_3_128 : every (price Packed.get 3) 128 128 = true := by decide +kernel
private theorem block_3_256 : every (price Packed.get 3) 256 128 = true := by decide +kernel
private theorem block_3_384 : every (price Packed.get 3) 384 97 = true := by decide +kernel
private theorem row3 : Priced Packed.get 3 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_3_0) (run block_3_128)) (join (a:=256) (n:=128) (m:=97) (run block_3_256) (run block_3_384)))

private theorem block_4_0 : every (price Packed.get 4) 0 128 = true := by decide +kernel
private theorem block_4_128 : every (price Packed.get 4) 128 128 = true := by decide +kernel
private theorem block_4_256 : every (price Packed.get 4) 256 128 = true := by decide +kernel
private theorem block_4_384 : every (price Packed.get 4) 384 97 = true := by decide +kernel
private theorem row4 : Priced Packed.get 4 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_4_0) (run block_4_128)) (join (a:=256) (n:=128) (m:=97) (run block_4_256) (run block_4_384)))

private theorem block_5_0 : every (price Packed.get 5) 0 128 = true := by decide +kernel
private theorem block_5_128 : every (price Packed.get 5) 128 128 = true := by decide +kernel
private theorem block_5_256 : every (price Packed.get 5) 256 128 = true := by decide +kernel
private theorem block_5_384 : every (price Packed.get 5) 384 97 = true := by decide +kernel
private theorem row5 : Priced Packed.get 5 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_5_0) (run block_5_128)) (join (a:=256) (n:=128) (m:=97) (run block_5_256) (run block_5_384)))

private theorem block_6_0 : every (price Packed.get 6) 0 128 = true := by decide +kernel
private theorem block_6_128 : every (price Packed.get 6) 128 128 = true := by decide +kernel
private theorem block_6_256 : every (price Packed.get 6) 256 128 = true := by decide +kernel
private theorem block_6_384 : every (price Packed.get 6) 384 97 = true := by decide +kernel
private theorem row6 : Priced Packed.get 6 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_6_0) (run block_6_128)) (join (a:=256) (n:=128) (m:=97) (run block_6_256) (run block_6_384)))

private theorem block_7_0 : every (price Packed.get 7) 0 128 = true := by decide +kernel
private theorem block_7_128 : every (price Packed.get 7) 128 128 = true := by decide +kernel
private theorem block_7_256 : every (price Packed.get 7) 256 128 = true := by decide +kernel
private theorem block_7_384 : every (price Packed.get 7) 384 97 = true := by decide +kernel
private theorem row7 : Priced Packed.get 7 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_7_0) (run block_7_128)) (join (a:=256) (n:=128) (m:=97) (run block_7_256) (run block_7_384)))

private theorem block_8_0 : every (price Packed.get 8) 0 128 = true := by decide +kernel
private theorem block_8_128 : every (price Packed.get 8) 128 128 = true := by decide +kernel
private theorem block_8_256 : every (price Packed.get 8) 256 128 = true := by decide +kernel
private theorem block_8_384 : every (price Packed.get 8) 384 97 = true := by decide +kernel
private theorem row8 : Priced Packed.get 8 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_8_0) (run block_8_128)) (join (a:=256) (n:=128) (m:=97) (run block_8_256) (run block_8_384)))

private theorem block_9_0 : every (price Packed.get 9) 0 128 = true := by decide +kernel
private theorem block_9_128 : every (price Packed.get 9) 128 128 = true := by decide +kernel
private theorem block_9_256 : every (price Packed.get 9) 256 128 = true := by decide +kernel
private theorem block_9_384 : every (price Packed.get 9) 384 97 = true := by decide +kernel
private theorem row9 : Priced Packed.get 9 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_9_0) (run block_9_128)) (join (a:=256) (n:=128) (m:=97) (run block_9_256) (run block_9_384)))

private theorem block_10_0 : every (price Packed.get 10) 0 128 = true := by decide +kernel
private theorem block_10_128 : every (price Packed.get 10) 128 128 = true := by decide +kernel
private theorem block_10_256 : every (price Packed.get 10) 256 128 = true := by decide +kernel
private theorem block_10_384 : every (price Packed.get 10) 384 97 = true := by decide +kernel
private theorem row10 : Priced Packed.get 10 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_10_0) (run block_10_128)) (join (a:=256) (n:=128) (m:=97) (run block_10_256) (run block_10_384)))

private theorem block_11_0 : every (price Packed.get 11) 0 128 = true := by decide +kernel
private theorem block_11_128 : every (price Packed.get 11) 128 128 = true := by decide +kernel
private theorem block_11_256 : every (price Packed.get 11) 256 128 = true := by decide +kernel
private theorem block_11_384 : every (price Packed.get 11) 384 97 = true := by decide +kernel
private theorem row11 : Priced Packed.get 11 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_11_0) (run block_11_128)) (join (a:=256) (n:=128) (m:=97) (run block_11_256) (run block_11_384)))

private theorem block_12_0 : every (price Packed.get 12) 0 128 = true := by decide +kernel
private theorem block_12_128 : every (price Packed.get 12) 128 128 = true := by decide +kernel
private theorem block_12_256 : every (price Packed.get 12) 256 128 = true := by decide +kernel
private theorem block_12_384 : every (price Packed.get 12) 384 97 = true := by decide +kernel
private theorem row12 : Priced Packed.get 12 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_12_0) (run block_12_128)) (join (a:=256) (n:=128) (m:=97) (run block_12_256) (run block_12_384)))

private theorem block_13_0 : every (price Packed.get 13) 0 128 = true := by decide +kernel
private theorem block_13_128 : every (price Packed.get 13) 128 128 = true := by decide +kernel
private theorem block_13_256 : every (price Packed.get 13) 256 128 = true := by decide +kernel
private theorem block_13_384 : every (price Packed.get 13) 384 97 = true := by decide +kernel
private theorem row13 : Priced Packed.get 13 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_13_0) (run block_13_128)) (join (a:=256) (n:=128) (m:=97) (run block_13_256) (run block_13_384)))

private theorem block_14_0 : every (price Packed.get 14) 0 128 = true := by decide +kernel
private theorem block_14_128 : every (price Packed.get 14) 128 128 = true := by decide +kernel
private theorem block_14_256 : every (price Packed.get 14) 256 128 = true := by decide +kernel
private theorem block_14_384 : every (price Packed.get 14) 384 97 = true := by decide +kernel
private theorem row14 : Priced Packed.get 14 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_14_0) (run block_14_128)) (join (a:=256) (n:=128) (m:=97) (run block_14_256) (run block_14_384)))

private theorem block_15_0 : every (price Packed.get 15) 0 128 = true := by decide +kernel
private theorem block_15_128 : every (price Packed.get 15) 128 128 = true := by decide +kernel
private theorem block_15_256 : every (price Packed.get 15) 256 128 = true := by decide +kernel
private theorem block_15_384 : every (price Packed.get 15) 384 97 = true := by decide +kernel
private theorem row15 : Priced Packed.get 15 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_15_0) (run block_15_128)) (join (a:=256) (n:=128) (m:=97) (run block_15_256) (run block_15_384)))

private theorem block_16_0 : every (price Packed.get 16) 0 128 = true := by decide +kernel
private theorem block_16_128 : every (price Packed.get 16) 128 128 = true := by decide +kernel
private theorem block_16_256 : every (price Packed.get 16) 256 128 = true := by decide +kernel
private theorem block_16_384 : every (price Packed.get 16) 384 97 = true := by decide +kernel
private theorem row16 : Priced Packed.get 16 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_16_0) (run block_16_128)) (join (a:=256) (n:=128) (m:=97) (run block_16_256) (run block_16_384)))

private theorem block_17_0 : every (price Packed.get 17) 0 128 = true := by decide +kernel
private theorem block_17_128 : every (price Packed.get 17) 128 128 = true := by decide +kernel
private theorem block_17_256 : every (price Packed.get 17) 256 128 = true := by decide +kernel
private theorem block_17_384 : every (price Packed.get 17) 384 97 = true := by decide +kernel
private theorem row17 : Priced Packed.get 17 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_17_0) (run block_17_128)) (join (a:=256) (n:=128) (m:=97) (run block_17_256) (run block_17_384)))

private theorem block_18_0 : every (price Packed.get 18) 0 128 = true := by decide +kernel
private theorem block_18_128 : every (price Packed.get 18) 128 128 = true := by decide +kernel
private theorem block_18_256 : every (price Packed.get 18) 256 128 = true := by decide +kernel
private theorem block_18_384 : every (price Packed.get 18) 384 97 = true := by decide +kernel
private theorem row18 : Priced Packed.get 18 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_18_0) (run block_18_128)) (join (a:=256) (n:=128) (m:=97) (run block_18_256) (run block_18_384)))

private theorem block_19_0 : every (price Packed.get 19) 0 128 = true := by decide +kernel
private theorem block_19_128 : every (price Packed.get 19) 128 128 = true := by decide +kernel
private theorem block_19_256 : every (price Packed.get 19) 256 128 = true := by decide +kernel
private theorem block_19_384 : every (price Packed.get 19) 384 97 = true := by decide +kernel
private theorem row19 : Priced Packed.get 19 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_19_0) (run block_19_128)) (join (a:=256) (n:=128) (m:=97) (run block_19_256) (run block_19_384)))

private theorem block_20_0 : every (price Packed.get 20) 0 128 = true := by decide +kernel
private theorem block_20_128 : every (price Packed.get 20) 128 128 = true := by decide +kernel
private theorem block_20_256 : every (price Packed.get 20) 256 128 = true := by decide +kernel
private theorem block_20_384 : every (price Packed.get 20) 384 97 = true := by decide +kernel
private theorem row20 : Priced Packed.get 20 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_20_0) (run block_20_128)) (join (a:=256) (n:=128) (m:=97) (run block_20_256) (run block_20_384)))

private theorem block_21_0 : every (price Packed.get 21) 0 128 = true := by decide +kernel
private theorem block_21_128 : every (price Packed.get 21) 128 128 = true := by decide +kernel
private theorem block_21_256 : every (price Packed.get 21) 256 128 = true := by decide +kernel
private theorem block_21_384 : every (price Packed.get 21) 384 97 = true := by decide +kernel
private theorem row21 : Priced Packed.get 21 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_21_0) (run block_21_128)) (join (a:=256) (n:=128) (m:=97) (run block_21_256) (run block_21_384)))

private theorem block_22_0 : every (price Packed.get 22) 0 128 = true := by decide +kernel
private theorem block_22_128 : every (price Packed.get 22) 128 128 = true := by decide +kernel
private theorem block_22_256 : every (price Packed.get 22) 256 128 = true := by decide +kernel
private theorem block_22_384 : every (price Packed.get 22) 384 97 = true := by decide +kernel
private theorem row22 : Priced Packed.get 22 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_22_0) (run block_22_128)) (join (a:=256) (n:=128) (m:=97) (run block_22_256) (run block_22_384)))

private theorem block_23_0 : every (price Packed.get 23) 0 128 = true := by decide +kernel
private theorem block_23_128 : every (price Packed.get 23) 128 128 = true := by decide +kernel
private theorem block_23_256 : every (price Packed.get 23) 256 128 = true := by decide +kernel
private theorem block_23_384 : every (price Packed.get 23) 384 97 = true := by decide +kernel
private theorem row23 : Priced Packed.get 23 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_23_0) (run block_23_128)) (join (a:=256) (n:=128) (m:=97) (run block_23_256) (run block_23_384)))

private theorem block_24_0 : every (price Packed.get 24) 0 128 = true := by decide +kernel
private theorem block_24_128 : every (price Packed.get 24) 128 128 = true := by decide +kernel
private theorem block_24_256 : every (price Packed.get 24) 256 128 = true := by decide +kernel
private theorem block_24_384 : every (price Packed.get 24) 384 97 = true := by decide +kernel
private theorem row24 : Priced Packed.get 24 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_24_0) (run block_24_128)) (join (a:=256) (n:=128) (m:=97) (run block_24_256) (run block_24_384)))

private theorem block_25_0 : every (price Packed.get 25) 0 128 = true := by decide +kernel
private theorem block_25_128 : every (price Packed.get 25) 128 128 = true := by decide +kernel
private theorem block_25_256 : every (price Packed.get 25) 256 128 = true := by decide +kernel
private theorem block_25_384 : every (price Packed.get 25) 384 97 = true := by decide +kernel
private theorem row25 : Priced Packed.get 25 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_25_0) (run block_25_128)) (join (a:=256) (n:=128) (m:=97) (run block_25_256) (run block_25_384)))

private theorem block_26_0 : every (price Packed.get 26) 0 128 = true := by decide +kernel
private theorem block_26_128 : every (price Packed.get 26) 128 128 = true := by decide +kernel
private theorem block_26_256 : every (price Packed.get 26) 256 128 = true := by decide +kernel
private theorem block_26_384 : every (price Packed.get 26) 384 97 = true := by decide +kernel
private theorem row26 : Priced Packed.get 26 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_26_0) (run block_26_128)) (join (a:=256) (n:=128) (m:=97) (run block_26_256) (run block_26_384)))

private theorem block_27_0 : every (price Packed.get 27) 0 128 = true := by decide +kernel
private theorem block_27_128 : every (price Packed.get 27) 128 128 = true := by decide +kernel
private theorem block_27_256 : every (price Packed.get 27) 256 128 = true := by decide +kernel
private theorem block_27_384 : every (price Packed.get 27) 384 97 = true := by decide +kernel
private theorem row27 : Priced Packed.get 27 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_27_0) (run block_27_128)) (join (a:=256) (n:=128) (m:=97) (run block_27_256) (run block_27_384)))

private theorem block_28_0 : every (price Packed.get 28) 0 128 = true := by decide +kernel
private theorem block_28_128 : every (price Packed.get 28) 128 128 = true := by decide +kernel
private theorem block_28_256 : every (price Packed.get 28) 256 128 = true := by decide +kernel
private theorem block_28_384 : every (price Packed.get 28) 384 97 = true := by decide +kernel
private theorem row28 : Priced Packed.get 28 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_28_0) (run block_28_128)) (join (a:=256) (n:=128) (m:=97) (run block_28_256) (run block_28_384)))

private theorem block_29_0 : every (price Packed.get 29) 0 128 = true := by decide +kernel
private theorem block_29_128 : every (price Packed.get 29) 128 128 = true := by decide +kernel
private theorem block_29_256 : every (price Packed.get 29) 256 128 = true := by decide +kernel
private theorem block_29_384 : every (price Packed.get 29) 384 97 = true := by decide +kernel
private theorem row29 : Priced Packed.get 29 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_29_0) (run block_29_128)) (join (a:=256) (n:=128) (m:=97) (run block_29_256) (run block_29_384)))

private theorem block_30_0 : every (price Packed.get 30) 0 128 = true := by decide +kernel
private theorem block_30_128 : every (price Packed.get 30) 128 128 = true := by decide +kernel
private theorem block_30_256 : every (price Packed.get 30) 256 128 = true := by decide +kernel
private theorem block_30_384 : every (price Packed.get 30) 384 97 = true := by decide +kernel
private theorem row30 : Priced Packed.get 30 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_30_0) (run block_30_128)) (join (a:=256) (n:=128) (m:=97) (run block_30_256) (run block_30_384)))

private theorem block_31_0 : every (price Packed.get 31) 0 128 = true := by decide +kernel
private theorem block_31_128 : every (price Packed.get 31) 128 128 = true := by decide +kernel
private theorem block_31_256 : every (price Packed.get 31) 256 128 = true := by decide +kernel
private theorem block_31_384 : every (price Packed.get 31) 384 97 = true := by decide +kernel
private theorem row31 : Priced Packed.get 31 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_31_0) (run block_31_128)) (join (a:=256) (n:=128) (m:=97) (run block_31_256) (run block_31_384)))

private theorem block_32_0 : every (price Packed.get 32) 0 128 = true := by decide +kernel
private theorem block_32_128 : every (price Packed.get 32) 128 128 = true := by decide +kernel
private theorem block_32_256 : every (price Packed.get 32) 256 128 = true := by decide +kernel
private theorem block_32_384 : every (price Packed.get 32) 384 97 = true := by decide +kernel
private theorem row32 : Priced Packed.get 32 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_32_0) (run block_32_128)) (join (a:=256) (n:=128) (m:=97) (run block_32_256) (run block_32_384)))

private theorem block_33_0 : every (price Packed.get 33) 0 128 = true := by decide +kernel
private theorem block_33_128 : every (price Packed.get 33) 128 128 = true := by decide +kernel
private theorem block_33_256 : every (price Packed.get 33) 256 128 = true := by decide +kernel
private theorem block_33_384 : every (price Packed.get 33) 384 97 = true := by decide +kernel
private theorem row33 : Priced Packed.get 33 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_33_0) (run block_33_128)) (join (a:=256) (n:=128) (m:=97) (run block_33_256) (run block_33_384)))

private theorem block_34_0 : every (price Packed.get 34) 0 128 = true := by decide +kernel
private theorem block_34_128 : every (price Packed.get 34) 128 128 = true := by decide +kernel
private theorem block_34_256 : every (price Packed.get 34) 256 128 = true := by decide +kernel
private theorem block_34_384 : every (price Packed.get 34) 384 97 = true := by decide +kernel
private theorem row34 : Priced Packed.get 34 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_34_0) (run block_34_128)) (join (a:=256) (n:=128) (m:=97) (run block_34_256) (run block_34_384)))

private theorem block_35_0 : every (price Packed.get 35) 0 128 = true := by decide +kernel
private theorem block_35_128 : every (price Packed.get 35) 128 128 = true := by decide +kernel
private theorem block_35_256 : every (price Packed.get 35) 256 128 = true := by decide +kernel
private theorem block_35_384 : every (price Packed.get 35) 384 97 = true := by decide +kernel
private theorem row35 : Priced Packed.get 35 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_35_0) (run block_35_128)) (join (a:=256) (n:=128) (m:=97) (run block_35_256) (run block_35_384)))

private theorem block_36_0 : every (price Packed.get 36) 0 128 = true := by decide +kernel
private theorem block_36_128 : every (price Packed.get 36) 128 128 = true := by decide +kernel
private theorem block_36_256 : every (price Packed.get 36) 256 128 = true := by decide +kernel
private theorem block_36_384 : every (price Packed.get 36) 384 97 = true := by decide +kernel
private theorem row36 : Priced Packed.get 36 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_36_0) (run block_36_128)) (join (a:=256) (n:=128) (m:=97) (run block_36_256) (run block_36_384)))

private theorem block_37_0 : every (price Packed.get 37) 0 128 = true := by decide +kernel
private theorem block_37_128 : every (price Packed.get 37) 128 128 = true := by decide +kernel
private theorem block_37_256 : every (price Packed.get 37) 256 128 = true := by decide +kernel
private theorem block_37_384 : every (price Packed.get 37) 384 97 = true := by decide +kernel
private theorem row37 : Priced Packed.get 37 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_37_0) (run block_37_128)) (join (a:=256) (n:=128) (m:=97) (run block_37_256) (run block_37_384)))

private theorem block_38_0 : every (price Packed.get 38) 0 128 = true := by decide +kernel
private theorem block_38_128 : every (price Packed.get 38) 128 128 = true := by decide +kernel
private theorem block_38_256 : every (price Packed.get 38) 256 128 = true := by decide +kernel
private theorem block_38_384 : every (price Packed.get 38) 384 97 = true := by decide +kernel
private theorem row38 : Priced Packed.get 38 :=
  (join (a:=0) (n:=256) (m:=225) (join (a:=0) (n:=128) (m:=128) (run block_38_0) (run block_38_128)) (join (a:=256) (n:=128) (m:=97) (run block_38_256) (run block_38_384)))

theorem all_entries : Verified Packed.get :=
  (join (a:=0) (n:=19) (m:=20) (join (a:=0) (n:=9) (m:=10) (join (a:=0) (n:=4) (m:=5) (join (a:=0) (n:=2) (m:=2) (join (a:=0) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=0) row0) (singleton (f:=Priced Packed.get) (a:=1) row1)) (join (a:=2) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=2) row2) (singleton (f:=Priced Packed.get) (a:=3) row3))) (join (a:=4) (n:=2) (m:=3) (join (a:=4) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=4) row4) (singleton (f:=Priced Packed.get) (a:=5) row5)) (join (a:=6) (n:=1) (m:=2) (singleton (f:=Priced Packed.get) (a:=6) row6) (join (a:=7) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=7) row7) (singleton (f:=Priced Packed.get) (a:=8) row8))))) (join (a:=9) (n:=5) (m:=5) (join (a:=9) (n:=2) (m:=3) (join (a:=9) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=9) row9) (singleton (f:=Priced Packed.get) (a:=10) row10)) (join (a:=11) (n:=1) (m:=2) (singleton (f:=Priced Packed.get) (a:=11) row11) (join (a:=12) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=12) row12) (singleton (f:=Priced Packed.get) (a:=13) row13)))) (join (a:=14) (n:=2) (m:=3) (join (a:=14) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=14) row14) (singleton (f:=Priced Packed.get) (a:=15) row15)) (join (a:=16) (n:=1) (m:=2) (singleton (f:=Priced Packed.get) (a:=16) row16) (join (a:=17) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=17) row17) (singleton (f:=Priced Packed.get) (a:=18) row18)))))) (join (a:=19) (n:=10) (m:=10) (join (a:=19) (n:=5) (m:=5) (join (a:=19) (n:=2) (m:=3) (join (a:=19) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=19) row19) (singleton (f:=Priced Packed.get) (a:=20) row20)) (join (a:=21) (n:=1) (m:=2) (singleton (f:=Priced Packed.get) (a:=21) row21) (join (a:=22) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=22) row22) (singleton (f:=Priced Packed.get) (a:=23) row23)))) (join (a:=24) (n:=2) (m:=3) (join (a:=24) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=24) row24) (singleton (f:=Priced Packed.get) (a:=25) row25)) (join (a:=26) (n:=1) (m:=2) (singleton (f:=Priced Packed.get) (a:=26) row26) (join (a:=27) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=27) row27) (singleton (f:=Priced Packed.get) (a:=28) row28))))) (join (a:=29) (n:=5) (m:=5) (join (a:=29) (n:=2) (m:=3) (join (a:=29) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=29) row29) (singleton (f:=Priced Packed.get) (a:=30) row30)) (join (a:=31) (n:=1) (m:=2) (singleton (f:=Priced Packed.get) (a:=31) row31) (join (a:=32) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=32) row32) (singleton (f:=Priced Packed.get) (a:=33) row33)))) (join (a:=34) (n:=2) (m:=3) (join (a:=34) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=34) row34) (singleton (f:=Priced Packed.get) (a:=35) row35)) (join (a:=36) (n:=1) (m:=2) (singleton (f:=Priced Packed.get) (a:=36) row36) (join (a:=37) (n:=1) (m:=1) (singleton (f:=Priced Packed.get) (a:=37) row37) (singleton (f:=Priced Packed.get) (a:=38) row38)))))))
#print axioms all_entries
end SourceKernel
