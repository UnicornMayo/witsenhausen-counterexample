import BlockPrice
namespace Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8000
set_option Elab.async false
private theorem parentMerge {f : Nat → Bool} {i n : Nat}
    (h : block f 0 i = true) (h' : block f i n = true) :
    block f 0 (i+n) = true := by
  unfold block at *
  rw [← List.range'_append_1, Nat.zero_add, List.all_append,h,h']
  rfl

private theorem part0 : block freshRow 0 4 = true := by decide +kernel
private theorem ok4 : block freshRow 0 4 = true :=
  parentMerge (i:=0) (n:=4) (by rfl) part0
private theorem part4 : block freshRow 4 4 = true := by decide +kernel
private theorem ok8 : block freshRow 0 8 = true :=
  parentMerge (i:=4) (n:=4) ok4 part4
private theorem part8 : block freshRow 8 4 = true := by decide +kernel
private theorem ok12 : block freshRow 0 12 = true :=
  parentMerge (i:=8) (n:=4) ok8 part8
private theorem part12 : block freshRow 12 4 = true := by decide +kernel
private theorem ok16 : block freshRow 0 16 = true :=
  parentMerge (i:=12) (n:=4) ok12 part12
private theorem part16 : block freshRow 16 4 = true := by decide +kernel
private theorem ok20 : block freshRow 0 20 = true :=
  parentMerge (i:=16) (n:=4) ok16 part16
private theorem part20 : block freshRow 20 4 = true := by decide +kernel
private theorem ok24 : block freshRow 0 24 = true :=
  parentMerge (i:=20) (n:=4) ok20 part20
private theorem part24 : block freshRow 24 4 = true := by decide +kernel
private theorem ok28 : block freshRow 0 28 = true :=
  parentMerge (i:=24) (n:=4) ok24 part24
private theorem part28 : block freshRow 28 4 = true := by decide +kernel
private theorem ok32 : block freshRow 0 32 = true :=
  parentMerge (i:=28) (n:=4) ok28 part28
private theorem part32 : block freshRow 32 4 = true := by decide +kernel
private theorem ok36 : block freshRow 0 36 = true :=
  parentMerge (i:=32) (n:=4) ok32 part32
private theorem part36 : block freshRow 36 4 = true := by decide +kernel
private theorem ok40 : block freshRow 0 40 = true :=
  parentMerge (i:=36) (n:=4) ok36 part36
private theorem part40 : block freshRow 40 4 = true := by decide +kernel
private theorem ok44 : block freshRow 0 44 = true :=
  parentMerge (i:=40) (n:=4) ok40 part40
private theorem part44 : block freshRow 44 4 = true := by decide +kernel
private theorem ok48 : block freshRow 0 48 = true :=
  parentMerge (i:=44) (n:=4) ok44 part44
private theorem part48 : block freshRow 48 4 = true := by decide +kernel
private theorem ok52 : block freshRow 0 52 = true :=
  parentMerge (i:=48) (n:=4) ok48 part48
private theorem part52 : block freshRow 52 4 = true := by decide +kernel
private theorem ok56 : block freshRow 0 56 = true :=
  parentMerge (i:=52) (n:=4) ok52 part52
private theorem part56 : block freshRow 56 4 = true := by decide +kernel
private theorem ok60 : block freshRow 0 60 = true :=
  parentMerge (i:=56) (n:=4) ok56 part56
private theorem part60 : block freshRow 60 4 = true := by decide +kernel
private theorem ok64 : block freshRow 0 64 = true :=
  parentMerge (i:=60) (n:=4) ok60 part60
private theorem part64 : block freshRow 64 4 = true := by decide +kernel
private theorem ok68 : block freshRow 0 68 = true :=
  parentMerge (i:=64) (n:=4) ok64 part64
private theorem part68 : block freshRow 68 4 = true := by decide +kernel
private theorem ok72 : block freshRow 0 72 = true :=
  parentMerge (i:=68) (n:=4) ok68 part68
private theorem part72 : block freshRow 72 4 = true := by decide +kernel
private theorem ok76 : block freshRow 0 76 = true :=
  parentMerge (i:=72) (n:=4) ok72 part72
private theorem part76 : block freshRow 76 4 = true := by decide +kernel
private theorem ok80 : block freshRow 0 80 = true :=
  parentMerge (i:=76) (n:=4) ok76 part76
private theorem part80 : block freshRow 80 4 = true := by decide +kernel
private theorem ok84 : block freshRow 0 84 = true :=
  parentMerge (i:=80) (n:=4) ok80 part80
private theorem part84 : block freshRow 84 4 = true := by decide +kernel
private theorem ok88 : block freshRow 0 88 = true :=
  parentMerge (i:=84) (n:=4) ok84 part84
private theorem part88 : block freshRow 88 4 = true := by decide +kernel
private theorem ok92 : block freshRow 0 92 = true :=
  parentMerge (i:=88) (n:=4) ok88 part88
private theorem part92 : block freshRow 92 4 = true := by decide +kernel
private theorem ok96 : block freshRow 0 96 = true :=
  parentMerge (i:=92) (n:=4) ok92 part92
private theorem part96 : block freshRow 96 4 = true := by decide +kernel
private theorem ok100 : block freshRow 0 100 = true :=
  parentMerge (i:=96) (n:=4) ok96 part96
private theorem part100 : block freshRow 100 4 = true := by decide +kernel
private theorem ok104 : block freshRow 0 104 = true :=
  parentMerge (i:=100) (n:=4) ok100 part100
private theorem part104 : block freshRow 104 4 = true := by decide +kernel
private theorem ok108 : block freshRow 0 108 = true :=
  parentMerge (i:=104) (n:=4) ok104 part104
private theorem part108 : block freshRow 108 4 = true := by decide +kernel
private theorem ok112 : block freshRow 0 112 = true :=
  parentMerge (i:=108) (n:=4) ok108 part108
private theorem part112 : block freshRow 112 4 = true := by decide +kernel
private theorem ok116 : block freshRow 0 116 = true :=
  parentMerge (i:=112) (n:=4) ok112 part112
private theorem part116 : block freshRow 116 4 = true := by decide +kernel
private theorem ok120 : block freshRow 0 120 = true :=
  parentMerge (i:=116) (n:=4) ok116 part116
private theorem part120 : block freshRow 120 4 = true := by decide +kernel
private theorem ok124 : block freshRow 0 124 = true :=
  parentMerge (i:=120) (n:=4) ok120 part120
private theorem part124 : block freshRow 124 4 = true := by decide +kernel
private theorem ok128 : block freshRow 0 128 = true :=
  parentMerge (i:=124) (n:=4) ok124 part124
private theorem part128 : block freshRow 128 4 = true := by decide +kernel
private theorem ok132 : block freshRow 0 132 = true :=
  parentMerge (i:=128) (n:=4) ok128 part128
private theorem part132 : block freshRow 132 4 = true := by decide +kernel
private theorem ok136 : block freshRow 0 136 = true :=
  parentMerge (i:=132) (n:=4) ok132 part132
private theorem part136 : block freshRow 136 4 = true := by decide +kernel
private theorem ok140 : block freshRow 0 140 = true :=
  parentMerge (i:=136) (n:=4) ok136 part136
private theorem part140 : block freshRow 140 4 = true := by decide +kernel
private theorem ok144 : block freshRow 0 144 = true :=
  parentMerge (i:=140) (n:=4) ok140 part140
private theorem part144 : block freshRow 144 4 = true := by decide +kernel
private theorem ok148 : block freshRow 0 148 = true :=
  parentMerge (i:=144) (n:=4) ok144 part144
private theorem part148 : block freshRow 148 4 = true := by decide +kernel
private theorem ok152 : block freshRow 0 152 = true :=
  parentMerge (i:=148) (n:=4) ok148 part148
private theorem part152 : block freshRow 152 4 = true := by decide +kernel
private theorem ok156 : block freshRow 0 156 = true :=
  parentMerge (i:=152) (n:=4) ok152 part152
private theorem part156 : block freshRow 156 4 = true := by decide +kernel
private theorem ok160 : block freshRow 0 160 = true :=
  parentMerge (i:=156) (n:=4) ok156 part156
private theorem part160 : block freshRow 160 4 = true := by decide +kernel
private theorem ok164 : block freshRow 0 164 = true :=
  parentMerge (i:=160) (n:=4) ok160 part160
private theorem part164 : block freshRow 164 4 = true := by decide +kernel
private theorem ok168 : block freshRow 0 168 = true :=
  parentMerge (i:=164) (n:=4) ok164 part164
private theorem part168 : block freshRow 168 4 = true := by decide +kernel
private theorem ok172 : block freshRow 0 172 = true :=
  parentMerge (i:=168) (n:=4) ok168 part168
private theorem part172 : block freshRow 172 4 = true := by decide +kernel
private theorem ok176 : block freshRow 0 176 = true :=
  parentMerge (i:=172) (n:=4) ok172 part172
private theorem part176 : block freshRow 176 4 = true := by decide +kernel
private theorem ok180 : block freshRow 0 180 = true :=
  parentMerge (i:=176) (n:=4) ok176 part176
private theorem part180 : block freshRow 180 4 = true := by decide +kernel
private theorem ok184 : block freshRow 0 184 = true :=
  parentMerge (i:=180) (n:=4) ok180 part180
private theorem part184 : block freshRow 184 4 = true := by decide +kernel
private theorem ok188 : block freshRow 0 188 = true :=
  parentMerge (i:=184) (n:=4) ok184 part184
private theorem part188 : block freshRow 188 4 = true := by decide +kernel
private theorem ok192 : block freshRow 0 192 = true :=
  parentMerge (i:=188) (n:=4) ok188 part188
private theorem part192 : block freshRow 192 4 = true := by decide +kernel
private theorem ok196 : block freshRow 0 196 = true :=
  parentMerge (i:=192) (n:=4) ok192 part192
private theorem part196 : block freshRow 196 4 = true := by decide +kernel
private theorem ok200 : block freshRow 0 200 = true :=
  parentMerge (i:=196) (n:=4) ok196 part196
private theorem part200 : block freshRow 200 4 = true := by decide +kernel
private theorem ok204 : block freshRow 0 204 = true :=
  parentMerge (i:=200) (n:=4) ok200 part200
private theorem part204 : block freshRow 204 4 = true := by decide +kernel
private theorem ok208 : block freshRow 0 208 = true :=
  parentMerge (i:=204) (n:=4) ok204 part204
private theorem part208 : block freshRow 208 4 = true := by decide +kernel
private theorem ok212 : block freshRow 0 212 = true :=
  parentMerge (i:=208) (n:=4) ok208 part208
private theorem part212 : block freshRow 212 4 = true := by decide +kernel
private theorem ok216 : block freshRow 0 216 = true :=
  parentMerge (i:=212) (n:=4) ok212 part212
private theorem part216 : block freshRow 216 4 = true := by decide +kernel
private theorem ok220 : block freshRow 0 220 = true :=
  parentMerge (i:=216) (n:=4) ok216 part216
private theorem part220 : block freshRow 220 4 = true := by decide +kernel
private theorem ok224 : block freshRow 0 224 = true :=
  parentMerge (i:=220) (n:=4) ok220 part220
private theorem part224 : block freshRow 224 4 = true := by decide +kernel
private theorem ok228 : block freshRow 0 228 = true :=
  parentMerge (i:=224) (n:=4) ok224 part224
private theorem part228 : block freshRow 228 4 = true := by decide +kernel
private theorem ok232 : block freshRow 0 232 = true :=
  parentMerge (i:=228) (n:=4) ok228 part228
private theorem part232 : block freshRow 232 4 = true := by decide +kernel
private theorem ok236 : block freshRow 0 236 = true :=
  parentMerge (i:=232) (n:=4) ok232 part232
private theorem part236 : block freshRow 236 4 = true := by decide +kernel
private theorem ok240 : block freshRow 0 240 = true :=
  parentMerge (i:=236) (n:=4) ok236 part236
private theorem part240 : block freshRow 240 4 = true := by decide +kernel
private theorem ok244 : block freshRow 0 244 = true :=
  parentMerge (i:=240) (n:=4) ok240 part240
private theorem part244 : block freshRow 244 4 = true := by decide +kernel
private theorem ok248 : block freshRow 0 248 = true :=
  parentMerge (i:=244) (n:=4) ok244 part244
private theorem part248 : block freshRow 248 4 = true := by decide +kernel
private theorem ok252 : block freshRow 0 252 = true :=
  parentMerge (i:=248) (n:=4) ok248 part248
private theorem part252 : block freshRow 252 4 = true := by decide +kernel
private theorem ok256 : block freshRow 0 256 = true :=
  parentMerge (i:=252) (n:=4) ok252 part252
private theorem part256 : block freshRow 256 4 = true := by decide +kernel
private theorem ok260 : block freshRow 0 260 = true :=
  parentMerge (i:=256) (n:=4) ok256 part256
private theorem part260 : block freshRow 260 4 = true := by decide +kernel
private theorem ok264 : block freshRow 0 264 = true :=
  parentMerge (i:=260) (n:=4) ok260 part260
private theorem part264 : block freshRow 264 4 = true := by decide +kernel
private theorem ok268 : block freshRow 0 268 = true :=
  parentMerge (i:=264) (n:=4) ok264 part264
private theorem part268 : block freshRow 268 4 = true := by decide +kernel
private theorem ok272 : block freshRow 0 272 = true :=
  parentMerge (i:=268) (n:=4) ok268 part268
private theorem part272 : block freshRow 272 4 = true := by decide +kernel
private theorem ok276 : block freshRow 0 276 = true :=
  parentMerge (i:=272) (n:=4) ok272 part272
private theorem part276 : block freshRow 276 4 = true := by decide +kernel
private theorem ok280 : block freshRow 0 280 = true :=
  parentMerge (i:=276) (n:=4) ok276 part276
private theorem part280 : block freshRow 280 4 = true := by decide +kernel
private theorem ok284 : block freshRow 0 284 = true :=
  parentMerge (i:=280) (n:=4) ok280 part280
private theorem part284 : block freshRow 284 4 = true := by decide +kernel
private theorem ok288 : block freshRow 0 288 = true :=
  parentMerge (i:=284) (n:=4) ok284 part284
private theorem part288 : block freshRow 288 4 = true := by decide +kernel
private theorem ok292 : block freshRow 0 292 = true :=
  parentMerge (i:=288) (n:=4) ok288 part288
private theorem part292 : block freshRow 292 4 = true := by decide +kernel
private theorem ok296 : block freshRow 0 296 = true :=
  parentMerge (i:=292) (n:=4) ok292 part292
private theorem part296 : block freshRow 296 4 = true := by decide +kernel
private theorem ok300 : block freshRow 0 300 = true :=
  parentMerge (i:=296) (n:=4) ok296 part296
private theorem part300 : block freshRow 300 4 = true := by decide +kernel
private theorem ok304 : block freshRow 0 304 = true :=
  parentMerge (i:=300) (n:=4) ok300 part300
private theorem part304 : block freshRow 304 4 = true := by decide +kernel
private theorem ok308 : block freshRow 0 308 = true :=
  parentMerge (i:=304) (n:=4) ok304 part304
private theorem part308 : block freshRow 308 4 = true := by decide +kernel
private theorem ok312 : block freshRow 0 312 = true :=
  parentMerge (i:=308) (n:=4) ok308 part308
private theorem part312 : block freshRow 312 4 = true := by decide +kernel
private theorem ok316 : block freshRow 0 316 = true :=
  parentMerge (i:=312) (n:=4) ok312 part312
private theorem part316 : block freshRow 316 4 = true := by decide +kernel
private theorem ok320 : block freshRow 0 320 = true :=
  parentMerge (i:=316) (n:=4) ok316 part316
private theorem part320 : block freshRow 320 4 = true := by decide +kernel
private theorem ok324 : block freshRow 0 324 = true :=
  parentMerge (i:=320) (n:=4) ok320 part320
private theorem part324 : block freshRow 324 4 = true := by decide +kernel
private theorem ok328 : block freshRow 0 328 = true :=
  parentMerge (i:=324) (n:=4) ok324 part324
private theorem part328 : block freshRow 328 4 = true := by decide +kernel
private theorem ok332 : block freshRow 0 332 = true :=
  parentMerge (i:=328) (n:=4) ok328 part328
private theorem part332 : block freshRow 332 4 = true := by decide +kernel
private theorem ok336 : block freshRow 0 336 = true :=
  parentMerge (i:=332) (n:=4) ok332 part332
private theorem part336 : block freshRow 336 4 = true := by decide +kernel
private theorem ok340 : block freshRow 0 340 = true :=
  parentMerge (i:=336) (n:=4) ok336 part336
private theorem part340 : block freshRow 340 4 = true := by decide +kernel
private theorem ok344 : block freshRow 0 344 = true :=
  parentMerge (i:=340) (n:=4) ok340 part340
private theorem part344 : block freshRow 344 4 = true := by decide +kernel
private theorem ok348 : block freshRow 0 348 = true :=
  parentMerge (i:=344) (n:=4) ok344 part344
private theorem part348 : block freshRow 348 4 = true := by decide +kernel
private theorem ok352 : block freshRow 0 352 = true :=
  parentMerge (i:=348) (n:=4) ok348 part348
private theorem part352 : block freshRow 352 4 = true := by decide +kernel
private theorem ok356 : block freshRow 0 356 = true :=
  parentMerge (i:=352) (n:=4) ok352 part352
private theorem part356 : block freshRow 356 4 = true := by decide +kernel
private theorem ok360 : block freshRow 0 360 = true :=
  parentMerge (i:=356) (n:=4) ok356 part356
private theorem part360 : block freshRow 360 4 = true := by decide +kernel
private theorem ok364 : block freshRow 0 364 = true :=
  parentMerge (i:=360) (n:=4) ok360 part360
private theorem part364 : block freshRow 364 4 = true := by decide +kernel
private theorem ok368 : block freshRow 0 368 = true :=
  parentMerge (i:=364) (n:=4) ok364 part364
private theorem part368 : block freshRow 368 4 = true := by decide +kernel
private theorem ok372 : block freshRow 0 372 = true :=
  parentMerge (i:=368) (n:=4) ok368 part368
private theorem part372 : block freshRow 372 4 = true := by decide +kernel
private theorem ok376 : block freshRow 0 376 = true :=
  parentMerge (i:=372) (n:=4) ok372 part372
private theorem part376 : block freshRow 376 4 = true := by decide +kernel
private theorem ok380 : block freshRow 0 380 = true :=
  parentMerge (i:=376) (n:=4) ok376 part376
private theorem part380 : block freshRow 380 4 = true := by decide +kernel
private theorem ok384 : block freshRow 0 384 = true :=
  parentMerge (i:=380) (n:=4) ok380 part380
private theorem part384 : block freshRow 384 4 = true := by decide +kernel
private theorem ok388 : block freshRow 0 388 = true :=
  parentMerge (i:=384) (n:=4) ok384 part384
private theorem part388 : block freshRow 388 4 = true := by decide +kernel
private theorem ok392 : block freshRow 0 392 = true :=
  parentMerge (i:=388) (n:=4) ok388 part388
private theorem part392 : block freshRow 392 4 = true := by decide +kernel
private theorem ok396 : block freshRow 0 396 = true :=
  parentMerge (i:=392) (n:=4) ok392 part392
private theorem part396 : block freshRow 396 4 = true := by decide +kernel
private theorem ok400 : block freshRow 0 400 = true :=
  parentMerge (i:=396) (n:=4) ok396 part396
private theorem part400 : block freshRow 400 4 = true := by decide +kernel
private theorem ok404 : block freshRow 0 404 = true :=
  parentMerge (i:=400) (n:=4) ok400 part400
private theorem part404 : block freshRow 404 4 = true := by decide +kernel
private theorem ok408 : block freshRow 0 408 = true :=
  parentMerge (i:=404) (n:=4) ok404 part404
private theorem part408 : block freshRow 408 4 = true := by decide +kernel
private theorem ok412 : block freshRow 0 412 = true :=
  parentMerge (i:=408) (n:=4) ok408 part408
private theorem part412 : block freshRow 412 4 = true := by decide +kernel
private theorem ok416 : block freshRow 0 416 = true :=
  parentMerge (i:=412) (n:=4) ok412 part412
private theorem part416 : block freshRow 416 4 = true := by decide +kernel
private theorem ok420 : block freshRow 0 420 = true :=
  parentMerge (i:=416) (n:=4) ok416 part416
private theorem part420 : block freshRow 420 4 = true := by decide +kernel
private theorem ok424 : block freshRow 0 424 = true :=
  parentMerge (i:=420) (n:=4) ok420 part420
private theorem part424 : block freshRow 424 4 = true := by decide +kernel
private theorem ok428 : block freshRow 0 428 = true :=
  parentMerge (i:=424) (n:=4) ok424 part424
private theorem part428 : block freshRow 428 4 = true := by decide +kernel
private theorem ok432 : block freshRow 0 432 = true :=
  parentMerge (i:=428) (n:=4) ok428 part428
private theorem part432 : block freshRow 432 4 = true := by decide +kernel
private theorem ok436 : block freshRow 0 436 = true :=
  parentMerge (i:=432) (n:=4) ok432 part432
private theorem part436 : block freshRow 436 4 = true := by decide +kernel
private theorem ok440 : block freshRow 0 440 = true :=
  parentMerge (i:=436) (n:=4) ok436 part436
private theorem part440 : block freshRow 440 4 = true := by decide +kernel
private theorem ok444 : block freshRow 0 444 = true :=
  parentMerge (i:=440) (n:=4) ok440 part440
private theorem part444 : block freshRow 444 4 = true := by decide +kernel
private theorem ok448 : block freshRow 0 448 = true :=
  parentMerge (i:=444) (n:=4) ok444 part444
private theorem part448 : block freshRow 448 4 = true := by decide +kernel
private theorem ok452 : block freshRow 0 452 = true :=
  parentMerge (i:=448) (n:=4) ok448 part448
private theorem part452 : block freshRow 452 4 = true := by decide +kernel
private theorem ok456 : block freshRow 0 456 = true :=
  parentMerge (i:=452) (n:=4) ok452 part452
private theorem part456 : block freshRow 456 4 = true := by decide +kernel
private theorem ok460 : block freshRow 0 460 = true :=
  parentMerge (i:=456) (n:=4) ok456 part456
private theorem part460 : block freshRow 460 4 = true := by decide +kernel
private theorem ok464 : block freshRow 0 464 = true :=
  parentMerge (i:=460) (n:=4) ok460 part460
private theorem part464 : block freshRow 464 4 = true := by decide +kernel
private theorem ok468 : block freshRow 0 468 = true :=
  parentMerge (i:=464) (n:=4) ok464 part464
private theorem part468 : block freshRow 468 4 = true := by decide +kernel
private theorem ok472 : block freshRow 0 472 = true :=
  parentMerge (i:=468) (n:=4) ok468 part468
private theorem part472 : block freshRow 472 4 = true := by decide +kernel
private theorem ok476 : block freshRow 0 476 = true :=
  parentMerge (i:=472) (n:=4) ok472 part472
private theorem part476 : block freshRow 476 4 = true := by decide +kernel
private theorem ok480 : block freshRow 0 480 = true :=
  parentMerge (i:=476) (n:=4) ok476 part476
private theorem part480 : block freshRow 480 4 = true := by decide +kernel
private theorem ok484 : block freshRow 0 484 = true :=
  parentMerge (i:=480) (n:=4) ok480 part480
private theorem part484 : block freshRow 484 4 = true := by decide +kernel
private theorem ok488 : block freshRow 0 488 = true :=
  parentMerge (i:=484) (n:=4) ok484 part484
private theorem part488 : block freshRow 488 4 = true := by decide +kernel
private theorem ok492 : block freshRow 0 492 = true :=
  parentMerge (i:=488) (n:=4) ok488 part488
private theorem part492 : block freshRow 492 4 = true := by decide +kernel
private theorem ok496 : block freshRow 0 496 = true :=
  parentMerge (i:=492) (n:=4) ok492 part492
private theorem part496 : block freshRow 496 4 = true := by decide +kernel
private theorem ok500 : block freshRow 0 500 = true :=
  parentMerge (i:=496) (n:=4) ok496 part496
private theorem part500 : block freshRow 500 4 = true := by decide +kernel
private theorem ok504 : block freshRow 0 504 = true :=
  parentMerge (i:=500) (n:=4) ok500 part500
private theorem part504 : block freshRow 504 4 = true := by decide +kernel
private theorem ok508 : block freshRow 0 508 = true :=
  parentMerge (i:=504) (n:=4) ok504 part504
private theorem part508 : block freshRow 508 4 = true := by decide +kernel
private theorem ok512 : block freshRow 0 512 = true :=
  parentMerge (i:=508) (n:=4) ok508 part508
private theorem part512 : block freshRow 512 4 = true := by decide +kernel
private theorem ok516 : block freshRow 0 516 = true :=
  parentMerge (i:=512) (n:=4) ok512 part512
private theorem part516 : block freshRow 516 4 = true := by decide +kernel
private theorem ok520 : block freshRow 0 520 = true :=
  parentMerge (i:=516) (n:=4) ok516 part516
private theorem part520 : block freshRow 520 4 = true := by decide +kernel
private theorem ok524 : block freshRow 0 524 = true :=
  parentMerge (i:=520) (n:=4) ok520 part520
private theorem part524 : block freshRow 524 4 = true := by decide +kernel
private theorem ok528 : block freshRow 0 528 = true :=
  parentMerge (i:=524) (n:=4) ok524 part524
private theorem part528 : block freshRow 528 4 = true := by decide +kernel
private theorem ok532 : block freshRow 0 532 = true :=
  parentMerge (i:=528) (n:=4) ok528 part528
private theorem part532 : block freshRow 532 4 = true := by decide +kernel
private theorem ok536 : block freshRow 0 536 = true :=
  parentMerge (i:=532) (n:=4) ok532 part532
private theorem part536 : block freshRow 536 4 = true := by decide +kernel
private theorem ok540 : block freshRow 0 540 = true :=
  parentMerge (i:=536) (n:=4) ok536 part536
private theorem part540 : block freshRow 540 4 = true := by decide +kernel
private theorem ok544 : block freshRow 0 544 = true :=
  parentMerge (i:=540) (n:=4) ok540 part540
private theorem part544 : block freshRow 544 4 = true := by decide +kernel
private theorem ok548 : block freshRow 0 548 = true :=
  parentMerge (i:=544) (n:=4) ok544 part544
private theorem part548 : block freshRow 548 4 = true := by decide +kernel
private theorem ok552 : block freshRow 0 552 = true :=
  parentMerge (i:=548) (n:=4) ok548 part548
private theorem part552 : block freshRow 552 4 = true := by decide +kernel
private theorem ok556 : block freshRow 0 556 = true :=
  parentMerge (i:=552) (n:=4) ok552 part552
private theorem part556 : block freshRow 556 4 = true := by decide +kernel
private theorem ok560 : block freshRow 0 560 = true :=
  parentMerge (i:=556) (n:=4) ok556 part556
private theorem part560 : block freshRow 560 4 = true := by decide +kernel
private theorem ok564 : block freshRow 0 564 = true :=
  parentMerge (i:=560) (n:=4) ok560 part560
private theorem part564 : block freshRow 564 4 = true := by decide +kernel
private theorem ok568 : block freshRow 0 568 = true :=
  parentMerge (i:=564) (n:=4) ok564 part564
private theorem part568 : block freshRow 568 4 = true := by decide +kernel
private theorem ok572 : block freshRow 0 572 = true :=
  parentMerge (i:=568) (n:=4) ok568 part568
private theorem part572 : block freshRow 572 4 = true := by decide +kernel
private theorem ok576 : block freshRow 0 576 = true :=
  parentMerge (i:=572) (n:=4) ok572 part572
private theorem part576 : block freshRow 576 4 = true := by decide +kernel
private theorem ok580 : block freshRow 0 580 = true :=
  parentMerge (i:=576) (n:=4) ok576 part576
private theorem part580 : block freshRow 580 4 = true := by decide +kernel
private theorem ok584 : block freshRow 0 584 = true :=
  parentMerge (i:=580) (n:=4) ok580 part580
private theorem part584 : block freshRow 584 4 = true := by decide +kernel
private theorem ok588 : block freshRow 0 588 = true :=
  parentMerge (i:=584) (n:=4) ok584 part584
private theorem part588 : block freshRow 588 4 = true := by decide +kernel
private theorem ok592 : block freshRow 0 592 = true :=
  parentMerge (i:=588) (n:=4) ok588 part588
private theorem part592 : block freshRow 592 4 = true := by decide +kernel
private theorem ok596 : block freshRow 0 596 = true :=
  parentMerge (i:=592) (n:=4) ok592 part592
private theorem part596 : block freshRow 596 4 = true := by decide +kernel
private theorem ok600 : block freshRow 0 600 = true :=
  parentMerge (i:=596) (n:=4) ok596 part596
private theorem part600 : block freshRow 600 4 = true := by decide +kernel
private theorem ok604 : block freshRow 0 604 = true :=
  parentMerge (i:=600) (n:=4) ok600 part600
private theorem part604 : block freshRow 604 4 = true := by decide +kernel
private theorem ok608 : block freshRow 0 608 = true :=
  parentMerge (i:=604) (n:=4) ok604 part604
private theorem part608 : block freshRow 608 4 = true := by decide +kernel
private theorem ok612 : block freshRow 0 612 = true :=
  parentMerge (i:=608) (n:=4) ok608 part608
private theorem part612 : block freshRow 612 4 = true := by decide +kernel
private theorem ok616 : block freshRow 0 616 = true :=
  parentMerge (i:=612) (n:=4) ok612 part612
private theorem part616 : block freshRow 616 4 = true := by decide +kernel
private theorem ok620 : block freshRow 0 620 = true :=
  parentMerge (i:=616) (n:=4) ok616 part616
private theorem part620 : block freshRow 620 4 = true := by decide +kernel
private theorem ok624 : block freshRow 0 624 = true :=
  parentMerge (i:=620) (n:=4) ok620 part620
private theorem part624 : block freshRow 624 4 = true := by decide +kernel
private theorem ok628 : block freshRow 0 628 = true :=
  parentMerge (i:=624) (n:=4) ok624 part624
private theorem part628 : block freshRow 628 4 = true := by decide +kernel
private theorem ok632 : block freshRow 0 632 = true :=
  parentMerge (i:=628) (n:=4) ok628 part628
private theorem part632 : block freshRow 632 4 = true := by decide +kernel
private theorem ok636 : block freshRow 0 636 = true :=
  parentMerge (i:=632) (n:=4) ok632 part632
private theorem part636 : block freshRow 636 4 = true := by decide +kernel
private theorem ok640 : block freshRow 0 640 = true :=
  parentMerge (i:=636) (n:=4) ok636 part636
private theorem part640 : block freshRow 640 4 = true := by decide +kernel
private theorem ok644 : block freshRow 0 644 = true :=
  parentMerge (i:=640) (n:=4) ok640 part640
private theorem part644 : block freshRow 644 4 = true := by decide +kernel
private theorem ok648 : block freshRow 0 648 = true :=
  parentMerge (i:=644) (n:=4) ok644 part644
private theorem part648 : block freshRow 648 4 = true := by decide +kernel
private theorem ok652 : block freshRow 0 652 = true :=
  parentMerge (i:=648) (n:=4) ok648 part648
private theorem part652 : block freshRow 652 4 = true := by decide +kernel
private theorem ok656 : block freshRow 0 656 = true :=
  parentMerge (i:=652) (n:=4) ok652 part652
private theorem part656 : block freshRow 656 4 = true := by decide +kernel
private theorem ok660 : block freshRow 0 660 = true :=
  parentMerge (i:=656) (n:=4) ok656 part656
private theorem part660 : block freshRow 660 4 = true := by decide +kernel
private theorem ok664 : block freshRow 0 664 = true :=
  parentMerge (i:=660) (n:=4) ok660 part660
private theorem part664 : block freshRow 664 4 = true := by decide +kernel
private theorem ok668 : block freshRow 0 668 = true :=
  parentMerge (i:=664) (n:=4) ok664 part664
private theorem part668 : block freshRow 668 4 = true := by decide +kernel
private theorem ok672 : block freshRow 0 672 = true :=
  parentMerge (i:=668) (n:=4) ok668 part668
private theorem part672 : block freshRow 672 4 = true := by decide +kernel
private theorem ok676 : block freshRow 0 676 = true :=
  parentMerge (i:=672) (n:=4) ok672 part672
private theorem part676 : block freshRow 676 4 = true := by decide +kernel
private theorem ok680 : block freshRow 0 680 = true :=
  parentMerge (i:=676) (n:=4) ok676 part676
private theorem part680 : block freshRow 680 4 = true := by decide +kernel
private theorem ok684 : block freshRow 0 684 = true :=
  parentMerge (i:=680) (n:=4) ok680 part680
private theorem part684 : block freshRow 684 4 = true := by decide +kernel
private theorem ok688 : block freshRow 0 688 = true :=
  parentMerge (i:=684) (n:=4) ok684 part684
private theorem part688 : block freshRow 688 4 = true := by decide +kernel
private theorem ok692 : block freshRow 0 692 = true :=
  parentMerge (i:=688) (n:=4) ok688 part688
private theorem part692 : block freshRow 692 4 = true := by decide +kernel
private theorem ok696 : block freshRow 0 696 = true :=
  parentMerge (i:=692) (n:=4) ok692 part692
private theorem part696 : block freshRow 696 4 = true := by decide +kernel
private theorem ok700 : block freshRow 0 700 = true :=
  parentMerge (i:=696) (n:=4) ok696 part696
private theorem part700 : block freshRow 700 4 = true := by decide +kernel
private theorem ok704 : block freshRow 0 704 = true :=
  parentMerge (i:=700) (n:=4) ok700 part700
private theorem part704 : block freshRow 704 4 = true := by decide +kernel
private theorem ok708 : block freshRow 0 708 = true :=
  parentMerge (i:=704) (n:=4) ok704 part704
private theorem part708 : block freshRow 708 4 = true := by decide +kernel
private theorem ok712 : block freshRow 0 712 = true :=
  parentMerge (i:=708) (n:=4) ok708 part708
private theorem part712 : block freshRow 712 4 = true := by decide +kernel
private theorem ok716 : block freshRow 0 716 = true :=
  parentMerge (i:=712) (n:=4) ok712 part712
private theorem part716 : block freshRow 716 4 = true := by decide +kernel
private theorem ok720 : block freshRow 0 720 = true :=
  parentMerge (i:=716) (n:=4) ok716 part716
private theorem part720 : block freshRow 720 4 = true := by decide +kernel
private theorem ok724 : block freshRow 0 724 = true :=
  parentMerge (i:=720) (n:=4) ok720 part720
private theorem part724 : block freshRow 724 4 = true := by decide +kernel
private theorem ok728 : block freshRow 0 728 = true :=
  parentMerge (i:=724) (n:=4) ok724 part724
private theorem part728 : block freshRow 728 4 = true := by decide +kernel
private theorem ok732 : block freshRow 0 732 = true :=
  parentMerge (i:=728) (n:=4) ok728 part728
private theorem part732 : block freshRow 732 4 = true := by decide +kernel
private theorem ok736 : block freshRow 0 736 = true :=
  parentMerge (i:=732) (n:=4) ok732 part732
private theorem part736 : block freshRow 736 4 = true := by decide +kernel
private theorem ok740 : block freshRow 0 740 = true :=
  parentMerge (i:=736) (n:=4) ok736 part736
private theorem part740 : block freshRow 740 4 = true := by decide +kernel
private theorem ok744 : block freshRow 0 744 = true :=
  parentMerge (i:=740) (n:=4) ok740 part740
private theorem part744 : block freshRow 744 4 = true := by decide +kernel
private theorem ok748 : block freshRow 0 748 = true :=
  parentMerge (i:=744) (n:=4) ok744 part744
private theorem part748 : block freshRow 748 4 = true := by decide +kernel
private theorem ok752 : block freshRow 0 752 = true :=
  parentMerge (i:=748) (n:=4) ok748 part748
private theorem part752 : block freshRow 752 4 = true := by decide +kernel
private theorem ok756 : block freshRow 0 756 = true :=
  parentMerge (i:=752) (n:=4) ok752 part752
private theorem part756 : block freshRow 756 4 = true := by decide +kernel
private theorem ok760 : block freshRow 0 760 = true :=
  parentMerge (i:=756) (n:=4) ok756 part756
private theorem part760 : block freshRow 760 4 = true := by decide +kernel
private theorem ok764 : block freshRow 0 764 = true :=
  parentMerge (i:=760) (n:=4) ok760 part760
private theorem part764 : block freshRow 764 4 = true := by decide +kernel
private theorem ok768 : block freshRow 0 768 = true :=
  parentMerge (i:=764) (n:=4) ok764 part764
private theorem part768 : block freshRow 768 4 = true := by decide +kernel
private theorem ok772 : block freshRow 0 772 = true :=
  parentMerge (i:=768) (n:=4) ok768 part768
private theorem part772 : block freshRow 772 4 = true := by decide +kernel
private theorem ok776 : block freshRow 0 776 = true :=
  parentMerge (i:=772) (n:=4) ok772 part772
private theorem part776 : block freshRow 776 4 = true := by decide +kernel
private theorem ok780 : block freshRow 0 780 = true :=
  parentMerge (i:=776) (n:=4) ok776 part776
private theorem part780 : block freshRow 780 4 = true := by decide +kernel
private theorem ok784 : block freshRow 0 784 = true :=
  parentMerge (i:=780) (n:=4) ok780 part780
private theorem part784 : block freshRow 784 4 = true := by decide +kernel
private theorem ok788 : block freshRow 0 788 = true :=
  parentMerge (i:=784) (n:=4) ok784 part784
private theorem part788 : block freshRow 788 4 = true := by decide +kernel
private theorem ok792 : block freshRow 0 792 = true :=
  parentMerge (i:=788) (n:=4) ok788 part788
private theorem part792 : block freshRow 792 4 = true := by decide +kernel
private theorem ok796 : block freshRow 0 796 = true :=
  parentMerge (i:=792) (n:=4) ok792 part792
private theorem part796 : block freshRow 796 4 = true := by decide +kernel
private theorem ok800 : block freshRow 0 800 = true :=
  parentMerge (i:=796) (n:=4) ok796 part796
private theorem part800 : block freshRow 800 4 = true := by decide +kernel
private theorem ok804 : block freshRow 0 804 = true :=
  parentMerge (i:=800) (n:=4) ok800 part800
private theorem part804 : block freshRow 804 4 = true := by decide +kernel
private theorem ok808 : block freshRow 0 808 = true :=
  parentMerge (i:=804) (n:=4) ok804 part804
private theorem part808 : block freshRow 808 4 = true := by decide +kernel
private theorem ok812 : block freshRow 0 812 = true :=
  parentMerge (i:=808) (n:=4) ok808 part808
private theorem part812 : block freshRow 812 4 = true := by decide +kernel
private theorem ok816 : block freshRow 0 816 = true :=
  parentMerge (i:=812) (n:=4) ok812 part812
private theorem part816 : block freshRow 816 4 = true := by decide +kernel
private theorem ok820 : block freshRow 0 820 = true :=
  parentMerge (i:=816) (n:=4) ok816 part816
private theorem part820 : block freshRow 820 4 = true := by decide +kernel
private theorem ok824 : block freshRow 0 824 = true :=
  parentMerge (i:=820) (n:=4) ok820 part820
private theorem part824 : block freshRow 824 4 = true := by decide +kernel
private theorem ok828 : block freshRow 0 828 = true :=
  parentMerge (i:=824) (n:=4) ok824 part824
private theorem part828 : block freshRow 828 4 = true := by decide +kernel
private theorem ok832 : block freshRow 0 832 = true :=
  parentMerge (i:=828) (n:=4) ok828 part828
private theorem part832 : block freshRow 832 4 = true := by decide +kernel
private theorem ok836 : block freshRow 0 836 = true :=
  parentMerge (i:=832) (n:=4) ok832 part832
private theorem part836 : block freshRow 836 4 = true := by decide +kernel
private theorem ok840 : block freshRow 0 840 = true :=
  parentMerge (i:=836) (n:=4) ok836 part836
private theorem part840 : block freshRow 840 4 = true := by decide +kernel
private theorem ok844 : block freshRow 0 844 = true :=
  parentMerge (i:=840) (n:=4) ok840 part840
private theorem part844 : block freshRow 844 4 = true := by decide +kernel
private theorem ok848 : block freshRow 0 848 = true :=
  parentMerge (i:=844) (n:=4) ok844 part844
private theorem part848 : block freshRow 848 4 = true := by decide +kernel
private theorem ok852 : block freshRow 0 852 = true :=
  parentMerge (i:=848) (n:=4) ok848 part848
private theorem part852 : block freshRow 852 4 = true := by decide +kernel
private theorem ok856 : block freshRow 0 856 = true :=
  parentMerge (i:=852) (n:=4) ok852 part852
private theorem part856 : block freshRow 856 4 = true := by decide +kernel
private theorem ok860 : block freshRow 0 860 = true :=
  parentMerge (i:=856) (n:=4) ok856 part856
private theorem part860 : block freshRow 860 4 = true := by decide +kernel
private theorem ok864 : block freshRow 0 864 = true :=
  parentMerge (i:=860) (n:=4) ok860 part860
private theorem part864 : block freshRow 864 4 = true := by decide +kernel
private theorem ok868 : block freshRow 0 868 = true :=
  parentMerge (i:=864) (n:=4) ok864 part864
private theorem part868 : block freshRow 868 4 = true := by decide +kernel
private theorem ok872 : block freshRow 0 872 = true :=
  parentMerge (i:=868) (n:=4) ok868 part868
private theorem part872 : block freshRow 872 4 = true := by decide +kernel
private theorem ok876 : block freshRow 0 876 = true :=
  parentMerge (i:=872) (n:=4) ok872 part872
private theorem part876 : block freshRow 876 4 = true := by decide +kernel
private theorem ok880 : block freshRow 0 880 = true :=
  parentMerge (i:=876) (n:=4) ok876 part876
private theorem part880 : block freshRow 880 4 = true := by decide +kernel
private theorem ok884 : block freshRow 0 884 = true :=
  parentMerge (i:=880) (n:=4) ok880 part880
private theorem part884 : block freshRow 884 4 = true := by decide +kernel
private theorem ok888 : block freshRow 0 888 = true :=
  parentMerge (i:=884) (n:=4) ok884 part884
private theorem part888 : block freshRow 888 4 = true := by decide +kernel
private theorem ok892 : block freshRow 0 892 = true :=
  parentMerge (i:=888) (n:=4) ok888 part888
private theorem part892 : block freshRow 892 4 = true := by decide +kernel
private theorem ok896 : block freshRow 0 896 = true :=
  parentMerge (i:=892) (n:=4) ok892 part892
private theorem part896 : block freshRow 896 4 = true := by decide +kernel
private theorem ok900 : block freshRow 0 900 = true :=
  parentMerge (i:=896) (n:=4) ok896 part896
private theorem part900 : block freshRow 900 4 = true := by decide +kernel
private theorem ok904 : block freshRow 0 904 = true :=
  parentMerge (i:=900) (n:=4) ok900 part900
private theorem part904 : block freshRow 904 4 = true := by decide +kernel
private theorem ok908 : block freshRow 0 908 = true :=
  parentMerge (i:=904) (n:=4) ok904 part904
private theorem part908 : block freshRow 908 4 = true := by decide +kernel
private theorem ok912 : block freshRow 0 912 = true :=
  parentMerge (i:=908) (n:=4) ok908 part908
private theorem part912 : block freshRow 912 4 = true := by decide +kernel
private theorem ok916 : block freshRow 0 916 = true :=
  parentMerge (i:=912) (n:=4) ok912 part912
private theorem part916 : block freshRow 916 4 = true := by decide +kernel
private theorem ok920 : block freshRow 0 920 = true :=
  parentMerge (i:=916) (n:=4) ok916 part916
private theorem part920 : block freshRow 920 4 = true := by decide +kernel
private theorem ok924 : block freshRow 0 924 = true :=
  parentMerge (i:=920) (n:=4) ok920 part920
private theorem part924 : block freshRow 924 4 = true := by decide +kernel
private theorem ok928 : block freshRow 0 928 = true :=
  parentMerge (i:=924) (n:=4) ok924 part924
private theorem part928 : block freshRow 928 4 = true := by decide +kernel
private theorem ok932 : block freshRow 0 932 = true :=
  parentMerge (i:=928) (n:=4) ok928 part928
private theorem part932 : block freshRow 932 4 = true := by decide +kernel
private theorem ok936 : block freshRow 0 936 = true :=
  parentMerge (i:=932) (n:=4) ok932 part932
private theorem part936 : block freshRow 936 4 = true := by decide +kernel
private theorem ok940 : block freshRow 0 940 = true :=
  parentMerge (i:=936) (n:=4) ok936 part936
private theorem part940 : block freshRow 940 4 = true := by decide +kernel
private theorem ok944 : block freshRow 0 944 = true :=
  parentMerge (i:=940) (n:=4) ok940 part940
private theorem part944 : block freshRow 944 4 = true := by decide +kernel
private theorem ok948 : block freshRow 0 948 = true :=
  parentMerge (i:=944) (n:=4) ok944 part944
private theorem part948 : block freshRow 948 4 = true := by decide +kernel
private theorem ok952 : block freshRow 0 952 = true :=
  parentMerge (i:=948) (n:=4) ok948 part948
private theorem part952 : block freshRow 952 4 = true := by decide +kernel
private theorem ok956 : block freshRow 0 956 = true :=
  parentMerge (i:=952) (n:=4) ok952 part952
private theorem part956 : block freshRow 956 4 = true := by decide +kernel
private theorem ok960 : block freshRow 0 960 = true :=
  parentMerge (i:=956) (n:=4) ok956 part956
private theorem part960 : block freshRow 960 1 = true := by decide +kernel
private theorem ok961 : block freshRow 0 961 = true :=
  parentMerge (i:=960) (n:=1) ok960 part960

theorem freshRow_checked (i : Grid.Pos) : freshRow i.val = true :=
  List.all_eq_true.mp ok961 i.val (by simp)
#print axioms freshRow_checked
end Packed
