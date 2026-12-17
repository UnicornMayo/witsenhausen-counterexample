import Vertex
namespace Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8000
set_option Elab.async false

theorem merge {f : Nat → Bool} {i n : Nat}
    (h : block f 0 i = true) (h' : block f i n = true) :
    block f 0 (i+n) = true := by
  unfold block at *
  rw [← List.range'_append_1, Nat.zero_add, List.all_append,h,h']
  rfl

private theorem part0 : block vertexRow 0 8 = true := by decide +kernel
private theorem ok8 : block vertexRow 0 8 = true :=
  merge (i:=0) (n:=8) (by rfl) part0
private theorem part8 : block vertexRow 8 8 = true := by decide +kernel
private theorem ok16 : block vertexRow 0 16 = true :=
  merge (i:=8) (n:=8) ok8 part8
private theorem part16 : block vertexRow 16 8 = true := by decide +kernel
private theorem ok24 : block vertexRow 0 24 = true :=
  merge (i:=16) (n:=8) ok16 part16
private theorem part24 : block vertexRow 24 8 = true := by decide +kernel
private theorem ok32 : block vertexRow 0 32 = true :=
  merge (i:=24) (n:=8) ok24 part24
private theorem part32 : block vertexRow 32 8 = true := by decide +kernel
private theorem ok40 : block vertexRow 0 40 = true :=
  merge (i:=32) (n:=8) ok32 part32
private theorem part40 : block vertexRow 40 8 = true := by decide +kernel
private theorem ok48 : block vertexRow 0 48 = true :=
  merge (i:=40) (n:=8) ok40 part40
private theorem part48 : block vertexRow 48 8 = true := by decide +kernel
private theorem ok56 : block vertexRow 0 56 = true :=
  merge (i:=48) (n:=8) ok48 part48
private theorem part56 : block vertexRow 56 8 = true := by decide +kernel
private theorem ok64 : block vertexRow 0 64 = true :=
  merge (i:=56) (n:=8) ok56 part56
private theorem part64 : block vertexRow 64 8 = true := by decide +kernel
private theorem ok72 : block vertexRow 0 72 = true :=
  merge (i:=64) (n:=8) ok64 part64
private theorem part72 : block vertexRow 72 8 = true := by decide +kernel
private theorem ok80 : block vertexRow 0 80 = true :=
  merge (i:=72) (n:=8) ok72 part72
private theorem part80 : block vertexRow 80 8 = true := by decide +kernel
private theorem ok88 : block vertexRow 0 88 = true :=
  merge (i:=80) (n:=8) ok80 part80
private theorem part88 : block vertexRow 88 8 = true := by decide +kernel
private theorem ok96 : block vertexRow 0 96 = true :=
  merge (i:=88) (n:=8) ok88 part88
private theorem part96 : block vertexRow 96 8 = true := by decide +kernel
private theorem ok104 : block vertexRow 0 104 = true :=
  merge (i:=96) (n:=8) ok96 part96
private theorem part104 : block vertexRow 104 8 = true := by decide +kernel
private theorem ok112 : block vertexRow 0 112 = true :=
  merge (i:=104) (n:=8) ok104 part104
private theorem part112 : block vertexRow 112 8 = true := by decide +kernel
private theorem ok120 : block vertexRow 0 120 = true :=
  merge (i:=112) (n:=8) ok112 part112
private theorem part120 : block vertexRow 120 8 = true := by decide +kernel
private theorem ok128 : block vertexRow 0 128 = true :=
  merge (i:=120) (n:=8) ok120 part120
private theorem part128 : block vertexRow 128 8 = true := by decide +kernel
private theorem ok136 : block vertexRow 0 136 = true :=
  merge (i:=128) (n:=8) ok128 part128
private theorem part136 : block vertexRow 136 8 = true := by decide +kernel
private theorem ok144 : block vertexRow 0 144 = true :=
  merge (i:=136) (n:=8) ok136 part136
private theorem part144 : block vertexRow 144 8 = true := by decide +kernel
private theorem ok152 : block vertexRow 0 152 = true :=
  merge (i:=144) (n:=8) ok144 part144
private theorem part152 : block vertexRow 152 8 = true := by decide +kernel
private theorem ok160 : block vertexRow 0 160 = true :=
  merge (i:=152) (n:=8) ok152 part152
private theorem part160 : block vertexRow 160 8 = true := by decide +kernel
private theorem ok168 : block vertexRow 0 168 = true :=
  merge (i:=160) (n:=8) ok160 part160
private theorem part168 : block vertexRow 168 8 = true := by decide +kernel
private theorem ok176 : block vertexRow 0 176 = true :=
  merge (i:=168) (n:=8) ok168 part168
private theorem part176 : block vertexRow 176 8 = true := by decide +kernel
private theorem ok184 : block vertexRow 0 184 = true :=
  merge (i:=176) (n:=8) ok176 part176
private theorem part184 : block vertexRow 184 8 = true := by decide +kernel
private theorem ok192 : block vertexRow 0 192 = true :=
  merge (i:=184) (n:=8) ok184 part184
private theorem part192 : block vertexRow 192 8 = true := by decide +kernel
private theorem ok200 : block vertexRow 0 200 = true :=
  merge (i:=192) (n:=8) ok192 part192
private theorem part200 : block vertexRow 200 8 = true := by decide +kernel
private theorem ok208 : block vertexRow 0 208 = true :=
  merge (i:=200) (n:=8) ok200 part200
private theorem part208 : block vertexRow 208 8 = true := by decide +kernel
private theorem ok216 : block vertexRow 0 216 = true :=
  merge (i:=208) (n:=8) ok208 part208
private theorem part216 : block vertexRow 216 8 = true := by decide +kernel
private theorem ok224 : block vertexRow 0 224 = true :=
  merge (i:=216) (n:=8) ok216 part216
private theorem part224 : block vertexRow 224 8 = true := by decide +kernel
private theorem ok232 : block vertexRow 0 232 = true :=
  merge (i:=224) (n:=8) ok224 part224
private theorem part232 : block vertexRow 232 8 = true := by decide +kernel
private theorem ok240 : block vertexRow 0 240 = true :=
  merge (i:=232) (n:=8) ok232 part232
private theorem part240 : block vertexRow 240 8 = true := by decide +kernel
private theorem ok248 : block vertexRow 0 248 = true :=
  merge (i:=240) (n:=8) ok240 part240
private theorem part248 : block vertexRow 248 8 = true := by decide +kernel
private theorem ok256 : block vertexRow 0 256 = true :=
  merge (i:=248) (n:=8) ok248 part248
private theorem part256 : block vertexRow 256 8 = true := by decide +kernel
private theorem ok264 : block vertexRow 0 264 = true :=
  merge (i:=256) (n:=8) ok256 part256
private theorem part264 : block vertexRow 264 8 = true := by decide +kernel
private theorem ok272 : block vertexRow 0 272 = true :=
  merge (i:=264) (n:=8) ok264 part264
private theorem part272 : block vertexRow 272 8 = true := by decide +kernel
private theorem ok280 : block vertexRow 0 280 = true :=
  merge (i:=272) (n:=8) ok272 part272
private theorem part280 : block vertexRow 280 8 = true := by decide +kernel
private theorem ok288 : block vertexRow 0 288 = true :=
  merge (i:=280) (n:=8) ok280 part280
private theorem part288 : block vertexRow 288 8 = true := by decide +kernel
private theorem ok296 : block vertexRow 0 296 = true :=
  merge (i:=288) (n:=8) ok288 part288
private theorem part296 : block vertexRow 296 8 = true := by decide +kernel
private theorem ok304 : block vertexRow 0 304 = true :=
  merge (i:=296) (n:=8) ok296 part296
private theorem part304 : block vertexRow 304 8 = true := by decide +kernel
private theorem ok312 : block vertexRow 0 312 = true :=
  merge (i:=304) (n:=8) ok304 part304
private theorem part312 : block vertexRow 312 8 = true := by decide +kernel
private theorem ok320 : block vertexRow 0 320 = true :=
  merge (i:=312) (n:=8) ok312 part312
private theorem part320 : block vertexRow 320 8 = true := by decide +kernel
private theorem ok328 : block vertexRow 0 328 = true :=
  merge (i:=320) (n:=8) ok320 part320
private theorem part328 : block vertexRow 328 8 = true := by decide +kernel
private theorem ok336 : block vertexRow 0 336 = true :=
  merge (i:=328) (n:=8) ok328 part328
private theorem part336 : block vertexRow 336 8 = true := by decide +kernel
private theorem ok344 : block vertexRow 0 344 = true :=
  merge (i:=336) (n:=8) ok336 part336
private theorem part344 : block vertexRow 344 8 = true := by decide +kernel
private theorem ok352 : block vertexRow 0 352 = true :=
  merge (i:=344) (n:=8) ok344 part344
private theorem part352 : block vertexRow 352 8 = true := by decide +kernel
private theorem ok360 : block vertexRow 0 360 = true :=
  merge (i:=352) (n:=8) ok352 part352
private theorem part360 : block vertexRow 360 8 = true := by decide +kernel
private theorem ok368 : block vertexRow 0 368 = true :=
  merge (i:=360) (n:=8) ok360 part360
private theorem part368 : block vertexRow 368 8 = true := by decide +kernel
private theorem ok376 : block vertexRow 0 376 = true :=
  merge (i:=368) (n:=8) ok368 part368
private theorem part376 : block vertexRow 376 8 = true := by decide +kernel
private theorem ok384 : block vertexRow 0 384 = true :=
  merge (i:=376) (n:=8) ok376 part376
private theorem part384 : block vertexRow 384 8 = true := by decide +kernel
private theorem ok392 : block vertexRow 0 392 = true :=
  merge (i:=384) (n:=8) ok384 part384
private theorem part392 : block vertexRow 392 8 = true := by decide +kernel
private theorem ok400 : block vertexRow 0 400 = true :=
  merge (i:=392) (n:=8) ok392 part392
private theorem part400 : block vertexRow 400 8 = true := by decide +kernel
private theorem ok408 : block vertexRow 0 408 = true :=
  merge (i:=400) (n:=8) ok400 part400
private theorem part408 : block vertexRow 408 8 = true := by decide +kernel
private theorem ok416 : block vertexRow 0 416 = true :=
  merge (i:=408) (n:=8) ok408 part408
private theorem part416 : block vertexRow 416 8 = true := by decide +kernel
private theorem ok424 : block vertexRow 0 424 = true :=
  merge (i:=416) (n:=8) ok416 part416
private theorem part424 : block vertexRow 424 8 = true := by decide +kernel
private theorem ok432 : block vertexRow 0 432 = true :=
  merge (i:=424) (n:=8) ok424 part424
private theorem part432 : block vertexRow 432 8 = true := by decide +kernel
private theorem ok440 : block vertexRow 0 440 = true :=
  merge (i:=432) (n:=8) ok432 part432
private theorem part440 : block vertexRow 440 8 = true := by decide +kernel
private theorem ok448 : block vertexRow 0 448 = true :=
  merge (i:=440) (n:=8) ok440 part440
private theorem part448 : block vertexRow 448 8 = true := by decide +kernel
private theorem ok456 : block vertexRow 0 456 = true :=
  merge (i:=448) (n:=8) ok448 part448
private theorem part456 : block vertexRow 456 8 = true := by decide +kernel
private theorem ok464 : block vertexRow 0 464 = true :=
  merge (i:=456) (n:=8) ok456 part456
private theorem part464 : block vertexRow 464 8 = true := by decide +kernel
private theorem ok472 : block vertexRow 0 472 = true :=
  merge (i:=464) (n:=8) ok464 part464
private theorem part472 : block vertexRow 472 8 = true := by decide +kernel
private theorem ok480 : block vertexRow 0 480 = true :=
  merge (i:=472) (n:=8) ok472 part472
private theorem part480 : block vertexRow 480 8 = true := by decide +kernel
private theorem ok488 : block vertexRow 0 488 = true :=
  merge (i:=480) (n:=8) ok480 part480
private theorem part488 : block vertexRow 488 8 = true := by decide +kernel
private theorem ok496 : block vertexRow 0 496 = true :=
  merge (i:=488) (n:=8) ok488 part488
private theorem part496 : block vertexRow 496 8 = true := by decide +kernel
private theorem ok504 : block vertexRow 0 504 = true :=
  merge (i:=496) (n:=8) ok496 part496
private theorem part504 : block vertexRow 504 8 = true := by decide +kernel
private theorem ok512 : block vertexRow 0 512 = true :=
  merge (i:=504) (n:=8) ok504 part504
private theorem part512 : block vertexRow 512 8 = true := by decide +kernel
private theorem ok520 : block vertexRow 0 520 = true :=
  merge (i:=512) (n:=8) ok512 part512
private theorem part520 : block vertexRow 520 8 = true := by decide +kernel
private theorem ok528 : block vertexRow 0 528 = true :=
  merge (i:=520) (n:=8) ok520 part520
private theorem part528 : block vertexRow 528 8 = true := by decide +kernel
private theorem ok536 : block vertexRow 0 536 = true :=
  merge (i:=528) (n:=8) ok528 part528
private theorem part536 : block vertexRow 536 8 = true := by decide +kernel
private theorem ok544 : block vertexRow 0 544 = true :=
  merge (i:=536) (n:=8) ok536 part536
private theorem part544 : block vertexRow 544 8 = true := by decide +kernel
private theorem ok552 : block vertexRow 0 552 = true :=
  merge (i:=544) (n:=8) ok544 part544
private theorem part552 : block vertexRow 552 8 = true := by decide +kernel
private theorem ok560 : block vertexRow 0 560 = true :=
  merge (i:=552) (n:=8) ok552 part552
private theorem part560 : block vertexRow 560 8 = true := by decide +kernel
private theorem ok568 : block vertexRow 0 568 = true :=
  merge (i:=560) (n:=8) ok560 part560
private theorem part568 : block vertexRow 568 8 = true := by decide +kernel
private theorem ok576 : block vertexRow 0 576 = true :=
  merge (i:=568) (n:=8) ok568 part568
private theorem part576 : block vertexRow 576 8 = true := by decide +kernel
private theorem ok584 : block vertexRow 0 584 = true :=
  merge (i:=576) (n:=8) ok576 part576
private theorem part584 : block vertexRow 584 8 = true := by decide +kernel
private theorem ok592 : block vertexRow 0 592 = true :=
  merge (i:=584) (n:=8) ok584 part584
private theorem part592 : block vertexRow 592 8 = true := by decide +kernel
private theorem ok600 : block vertexRow 0 600 = true :=
  merge (i:=592) (n:=8) ok592 part592
private theorem part600 : block vertexRow 600 8 = true := by decide +kernel
private theorem ok608 : block vertexRow 0 608 = true :=
  merge (i:=600) (n:=8) ok600 part600
private theorem part608 : block vertexRow 608 8 = true := by decide +kernel
private theorem ok616 : block vertexRow 0 616 = true :=
  merge (i:=608) (n:=8) ok608 part608
private theorem part616 : block vertexRow 616 8 = true := by decide +kernel
private theorem ok624 : block vertexRow 0 624 = true :=
  merge (i:=616) (n:=8) ok616 part616
private theorem part624 : block vertexRow 624 8 = true := by decide +kernel
private theorem ok632 : block vertexRow 0 632 = true :=
  merge (i:=624) (n:=8) ok624 part624
private theorem part632 : block vertexRow 632 8 = true := by decide +kernel
private theorem ok640 : block vertexRow 0 640 = true :=
  merge (i:=632) (n:=8) ok632 part632
private theorem part640 : block vertexRow 640 8 = true := by decide +kernel
private theorem ok648 : block vertexRow 0 648 = true :=
  merge (i:=640) (n:=8) ok640 part640
private theorem part648 : block vertexRow 648 8 = true := by decide +kernel
private theorem ok656 : block vertexRow 0 656 = true :=
  merge (i:=648) (n:=8) ok648 part648
private theorem part656 : block vertexRow 656 8 = true := by decide +kernel
private theorem ok664 : block vertexRow 0 664 = true :=
  merge (i:=656) (n:=8) ok656 part656
private theorem part664 : block vertexRow 664 8 = true := by decide +kernel
private theorem ok672 : block vertexRow 0 672 = true :=
  merge (i:=664) (n:=8) ok664 part664
private theorem part672 : block vertexRow 672 8 = true := by decide +kernel
private theorem ok680 : block vertexRow 0 680 = true :=
  merge (i:=672) (n:=8) ok672 part672
private theorem part680 : block vertexRow 680 8 = true := by decide +kernel
private theorem ok688 : block vertexRow 0 688 = true :=
  merge (i:=680) (n:=8) ok680 part680
private theorem part688 : block vertexRow 688 8 = true := by decide +kernel
private theorem ok696 : block vertexRow 0 696 = true :=
  merge (i:=688) (n:=8) ok688 part688
private theorem part696 : block vertexRow 696 8 = true := by decide +kernel
private theorem ok704 : block vertexRow 0 704 = true :=
  merge (i:=696) (n:=8) ok696 part696
private theorem part704 : block vertexRow 704 8 = true := by decide +kernel
private theorem ok712 : block vertexRow 0 712 = true :=
  merge (i:=704) (n:=8) ok704 part704
private theorem part712 : block vertexRow 712 8 = true := by decide +kernel
private theorem ok720 : block vertexRow 0 720 = true :=
  merge (i:=712) (n:=8) ok712 part712
private theorem part720 : block vertexRow 720 8 = true := by decide +kernel
private theorem ok728 : block vertexRow 0 728 = true :=
  merge (i:=720) (n:=8) ok720 part720
private theorem part728 : block vertexRow 728 8 = true := by decide +kernel
private theorem ok736 : block vertexRow 0 736 = true :=
  merge (i:=728) (n:=8) ok728 part728
private theorem part736 : block vertexRow 736 8 = true := by decide +kernel
private theorem ok744 : block vertexRow 0 744 = true :=
  merge (i:=736) (n:=8) ok736 part736
private theorem part744 : block vertexRow 744 8 = true := by decide +kernel
private theorem ok752 : block vertexRow 0 752 = true :=
  merge (i:=744) (n:=8) ok744 part744
private theorem part752 : block vertexRow 752 8 = true := by decide +kernel
private theorem ok760 : block vertexRow 0 760 = true :=
  merge (i:=752) (n:=8) ok752 part752
private theorem part760 : block vertexRow 760 8 = true := by decide +kernel
private theorem ok768 : block vertexRow 0 768 = true :=
  merge (i:=760) (n:=8) ok760 part760
private theorem part768 : block vertexRow 768 8 = true := by decide +kernel
private theorem ok776 : block vertexRow 0 776 = true :=
  merge (i:=768) (n:=8) ok768 part768
private theorem part776 : block vertexRow 776 8 = true := by decide +kernel
private theorem ok784 : block vertexRow 0 784 = true :=
  merge (i:=776) (n:=8) ok776 part776
private theorem part784 : block vertexRow 784 8 = true := by decide +kernel
private theorem ok792 : block vertexRow 0 792 = true :=
  merge (i:=784) (n:=8) ok784 part784
private theorem part792 : block vertexRow 792 8 = true := by decide +kernel
private theorem ok800 : block vertexRow 0 800 = true :=
  merge (i:=792) (n:=8) ok792 part792
private theorem part800 : block vertexRow 800 8 = true := by decide +kernel
private theorem ok808 : block vertexRow 0 808 = true :=
  merge (i:=800) (n:=8) ok800 part800
private theorem part808 : block vertexRow 808 8 = true := by decide +kernel
private theorem ok816 : block vertexRow 0 816 = true :=
  merge (i:=808) (n:=8) ok808 part808
private theorem part816 : block vertexRow 816 8 = true := by decide +kernel
private theorem ok824 : block vertexRow 0 824 = true :=
  merge (i:=816) (n:=8) ok816 part816
private theorem part824 : block vertexRow 824 8 = true := by decide +kernel
private theorem ok832 : block vertexRow 0 832 = true :=
  merge (i:=824) (n:=8) ok824 part824
private theorem part832 : block vertexRow 832 8 = true := by decide +kernel
private theorem ok840 : block vertexRow 0 840 = true :=
  merge (i:=832) (n:=8) ok832 part832
private theorem part840 : block vertexRow 840 8 = true := by decide +kernel
private theorem ok848 : block vertexRow 0 848 = true :=
  merge (i:=840) (n:=8) ok840 part840
private theorem part848 : block vertexRow 848 8 = true := by decide +kernel
private theorem ok856 : block vertexRow 0 856 = true :=
  merge (i:=848) (n:=8) ok848 part848
private theorem part856 : block vertexRow 856 8 = true := by decide +kernel
private theorem ok864 : block vertexRow 0 864 = true :=
  merge (i:=856) (n:=8) ok856 part856
private theorem part864 : block vertexRow 864 8 = true := by decide +kernel
private theorem ok872 : block vertexRow 0 872 = true :=
  merge (i:=864) (n:=8) ok864 part864
private theorem part872 : block vertexRow 872 8 = true := by decide +kernel
private theorem ok880 : block vertexRow 0 880 = true :=
  merge (i:=872) (n:=8) ok872 part872
private theorem part880 : block vertexRow 880 8 = true := by decide +kernel
private theorem ok888 : block vertexRow 0 888 = true :=
  merge (i:=880) (n:=8) ok880 part880
private theorem part888 : block vertexRow 888 8 = true := by decide +kernel
private theorem ok896 : block vertexRow 0 896 = true :=
  merge (i:=888) (n:=8) ok888 part888
private theorem part896 : block vertexRow 896 8 = true := by decide +kernel
private theorem ok904 : block vertexRow 0 904 = true :=
  merge (i:=896) (n:=8) ok896 part896
private theorem part904 : block vertexRow 904 8 = true := by decide +kernel
private theorem ok912 : block vertexRow 0 912 = true :=
  merge (i:=904) (n:=8) ok904 part904
private theorem part912 : block vertexRow 912 8 = true := by decide +kernel
private theorem ok920 : block vertexRow 0 920 = true :=
  merge (i:=912) (n:=8) ok912 part912
private theorem part920 : block vertexRow 920 8 = true := by decide +kernel
private theorem ok928 : block vertexRow 0 928 = true :=
  merge (i:=920) (n:=8) ok920 part920
private theorem part928 : block vertexRow 928 8 = true := by decide +kernel
private theorem ok936 : block vertexRow 0 936 = true :=
  merge (i:=928) (n:=8) ok928 part928
private theorem part936 : block vertexRow 936 8 = true := by decide +kernel
private theorem ok944 : block vertexRow 0 944 = true :=
  merge (i:=936) (n:=8) ok936 part936
private theorem part944 : block vertexRow 944 8 = true := by decide +kernel
private theorem ok952 : block vertexRow 0 952 = true :=
  merge (i:=944) (n:=8) ok944 part944
private theorem part952 : block vertexRow 952 8 = true := by decide +kernel
private theorem ok960 : block vertexRow 0 960 = true :=
  merge (i:=952) (n:=8) ok952 part952
private theorem part960 : block vertexRow 960 1 = true := by decide +kernel
private theorem ok961 : block vertexRow 0 961 = true :=
  merge (i:=960) (n:=1) ok960 part960

theorem vertexRow_checked (i : Grid.Pos) : vertexRow i.val = true :=
  List.all_eq_true.mp ok961 i.val (by simp)
#print axioms vertexRow_checked
end Packed
