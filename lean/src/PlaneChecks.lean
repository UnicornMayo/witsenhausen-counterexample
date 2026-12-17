import Corner
namespace Forest
set_option maxRecDepth 7000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem t0 : rangeCheck (onLeaf checkPlane) 0 112 = true := by decide +kernel
private theorem b112 : rangeCheck (onLeaf checkPlane) 0 112 = true := more (i:=0) (j:=112) (by rfl) t0 rfl
private theorem t112 : rangeCheck (onLeaf checkPlane) 112 112 = true := by decide +kernel
private theorem b224 : rangeCheck (onLeaf checkPlane) 0 224 = true := more (i:=112) (j:=112) b112 t112 rfl
private theorem t224 : rangeCheck (onLeaf checkPlane) 224 112 = true := by decide +kernel
private theorem b336 : rangeCheck (onLeaf checkPlane) 0 336 = true := more (i:=224) (j:=112) b224 t224 rfl
private theorem t336 : rangeCheck (onLeaf checkPlane) 336 112 = true := by decide +kernel
private theorem b448 : rangeCheck (onLeaf checkPlane) 0 448 = true := more (i:=336) (j:=112) b336 t336 rfl
private theorem t448 : rangeCheck (onLeaf checkPlane) 448 112 = true := by decide +kernel
private theorem b560 : rangeCheck (onLeaf checkPlane) 0 560 = true := more (i:=448) (j:=112) b448 t448 rfl
private theorem t560 : rangeCheck (onLeaf checkPlane) 560 112 = true := by decide +kernel
private theorem b672 : rangeCheck (onLeaf checkPlane) 0 672 = true := more (i:=560) (j:=112) b560 t560 rfl
private theorem t672 : rangeCheck (onLeaf checkPlane) 672 112 = true := by decide +kernel
private theorem b784 : rangeCheck (onLeaf checkPlane) 0 784 = true := more (i:=672) (j:=112) b672 t672 rfl
private theorem t784 : rangeCheck (onLeaf checkPlane) 784 112 = true := by decide +kernel
private theorem b896 : rangeCheck (onLeaf checkPlane) 0 896 = true := more (i:=784) (j:=112) b784 t784 rfl
private theorem t896 : rangeCheck (onLeaf checkPlane) 896 112 = true := by decide +kernel
private theorem b1008 : rangeCheck (onLeaf checkPlane) 0 1008 = true := more (i:=896) (j:=112) b896 t896 rfl
private theorem t1008 : rangeCheck (onLeaf checkPlane) 1008 112 = true := by decide +kernel
private theorem b1120 : rangeCheck (onLeaf checkPlane) 0 1120 = true := more (i:=1008) (j:=112) b1008 t1008 rfl
private theorem t1120 : rangeCheck (onLeaf checkPlane) 1120 112 = true := by decide +kernel
private theorem b1232 : rangeCheck (onLeaf checkPlane) 0 1232 = true := more (i:=1120) (j:=112) b1120 t1120 rfl
private theorem t1232 : rangeCheck (onLeaf checkPlane) 1232 112 = true := by decide +kernel
private theorem b1344 : rangeCheck (onLeaf checkPlane) 0 1344 = true := more (i:=1232) (j:=112) b1232 t1232 rfl
private theorem t1344 : rangeCheck (onLeaf checkPlane) 1344 112 = true := by decide +kernel
private theorem b1456 : rangeCheck (onLeaf checkPlane) 0 1456 = true := more (i:=1344) (j:=112) b1344 t1344 rfl
private theorem t1456 : rangeCheck (onLeaf checkPlane) 1456 112 = true := by decide +kernel
private theorem b1568 : rangeCheck (onLeaf checkPlane) 0 1568 = true := more (i:=1456) (j:=112) b1456 t1456 rfl
private theorem t1568 : rangeCheck (onLeaf checkPlane) 1568 112 = true := by decide +kernel
private theorem b1680 : rangeCheck (onLeaf checkPlane) 0 1680 = true := more (i:=1568) (j:=112) b1568 t1568 rfl
private theorem t1680 : rangeCheck (onLeaf checkPlane) 1680 112 = true := by decide +kernel
private theorem b1792 : rangeCheck (onLeaf checkPlane) 0 1792 = true := more (i:=1680) (j:=112) b1680 t1680 rfl
private theorem t1792 : rangeCheck (onLeaf checkPlane) 1792 112 = true := by decide +kernel
private theorem b1904 : rangeCheck (onLeaf checkPlane) 0 1904 = true := more (i:=1792) (j:=112) b1792 t1792 rfl
private theorem t1904 : rangeCheck (onLeaf checkPlane) 1904 112 = true := by decide +kernel
private theorem b2016 : rangeCheck (onLeaf checkPlane) 0 2016 = true := more (i:=1904) (j:=112) b1904 t1904 rfl
private theorem t2016 : rangeCheck (onLeaf checkPlane) 2016 112 = true := by decide +kernel
private theorem b2128 : rangeCheck (onLeaf checkPlane) 0 2128 = true := more (i:=2016) (j:=112) b2016 t2016 rfl
private theorem t2128 : rangeCheck (onLeaf checkPlane) 2128 112 = true := by decide +kernel
private theorem b2240 : rangeCheck (onLeaf checkPlane) 0 2240 = true := more (i:=2128) (j:=112) b2128 t2128 rfl
private theorem t2240 : rangeCheck (onLeaf checkPlane) 2240 112 = true := by decide +kernel
private theorem b2352 : rangeCheck (onLeaf checkPlane) 0 2352 = true := more (i:=2240) (j:=112) b2240 t2240 rfl
private theorem t2352 : rangeCheck (onLeaf checkPlane) 2352 112 = true := by decide +kernel
private theorem b2464 : rangeCheck (onLeaf checkPlane) 0 2464 = true := more (i:=2352) (j:=112) b2352 t2352 rfl
private theorem t2464 : rangeCheck (onLeaf checkPlane) 2464 112 = true := by decide +kernel
private theorem b2576 : rangeCheck (onLeaf checkPlane) 0 2576 = true := more (i:=2464) (j:=112) b2464 t2464 rfl
private theorem t2576 : rangeCheck (onLeaf checkPlane) 2576 112 = true := by decide +kernel
private theorem b2688 : rangeCheck (onLeaf checkPlane) 0 2688 = true := more (i:=2576) (j:=112) b2576 t2576 rfl
private theorem t2688 : rangeCheck (onLeaf checkPlane) 2688 112 = true := by decide +kernel
private theorem b2800 : rangeCheck (onLeaf checkPlane) 0 2800 = true := more (i:=2688) (j:=112) b2688 t2688 rfl
private theorem t2800 : rangeCheck (onLeaf checkPlane) 2800 112 = true := by decide +kernel
private theorem b2912 : rangeCheck (onLeaf checkPlane) 0 2912 = true := more (i:=2800) (j:=112) b2800 t2800 rfl
private theorem t2912 : rangeCheck (onLeaf checkPlane) 2912 112 = true := by decide +kernel
private theorem b3024 : rangeCheck (onLeaf checkPlane) 0 3024 = true := more (i:=2912) (j:=112) b2912 t2912 rfl
private theorem t3024 : rangeCheck (onLeaf checkPlane) 3024 112 = true := by decide +kernel
private theorem b3136 : rangeCheck (onLeaf checkPlane) 0 3136 = true := more (i:=3024) (j:=112) b3024 t3024 rfl
private theorem t3136 : rangeCheck (onLeaf checkPlane) 3136 112 = true := by decide +kernel
private theorem b3248 : rangeCheck (onLeaf checkPlane) 0 3248 = true := more (i:=3136) (j:=112) b3136 t3136 rfl
private theorem t3248 : rangeCheck (onLeaf checkPlane) 3248 112 = true := by decide +kernel
private theorem b3360 : rangeCheck (onLeaf checkPlane) 0 3360 = true := more (i:=3248) (j:=112) b3248 t3248 rfl
private theorem t3360 : rangeCheck (onLeaf checkPlane) 3360 112 = true := by decide +kernel
private theorem b3472 : rangeCheck (onLeaf checkPlane) 0 3472 = true := more (i:=3360) (j:=112) b3360 t3360 rfl
private theorem t3472 : rangeCheck (onLeaf checkPlane) 3472 112 = true := by decide +kernel
private theorem b3584 : rangeCheck (onLeaf checkPlane) 0 3584 = true := more (i:=3472) (j:=112) b3472 t3472 rfl
private theorem t3584 : rangeCheck (onLeaf checkPlane) 3584 112 = true := by decide +kernel
private theorem b3696 : rangeCheck (onLeaf checkPlane) 0 3696 = true := more (i:=3584) (j:=112) b3584 t3584 rfl
private theorem t3696 : rangeCheck (onLeaf checkPlane) 3696 112 = true := by decide +kernel
private theorem b3808 : rangeCheck (onLeaf checkPlane) 0 3808 = true := more (i:=3696) (j:=112) b3696 t3696 rfl
private theorem t3808 : rangeCheck (onLeaf checkPlane) 3808 112 = true := by decide +kernel
private theorem b3920 : rangeCheck (onLeaf checkPlane) 0 3920 = true := more (i:=3808) (j:=112) b3808 t3808 rfl
private theorem t3920 : rangeCheck (onLeaf checkPlane) 3920 112 = true := by decide +kernel
private theorem b4032 : rangeCheck (onLeaf checkPlane) 0 4032 = true := more (i:=3920) (j:=112) b3920 t3920 rfl
private theorem t4032 : rangeCheck (onLeaf checkPlane) 4032 112 = true := by decide +kernel
private theorem b4144 : rangeCheck (onLeaf checkPlane) 0 4144 = true := more (i:=4032) (j:=112) b4032 t4032 rfl
private theorem t4144 : rangeCheck (onLeaf checkPlane) 4144 112 = true := by decide +kernel
private theorem b4256 : rangeCheck (onLeaf checkPlane) 0 4256 = true := more (i:=4144) (j:=112) b4144 t4144 rfl
private theorem t4256 : rangeCheck (onLeaf checkPlane) 4256 112 = true := by decide +kernel
private theorem b4368 : rangeCheck (onLeaf checkPlane) 0 4368 = true := more (i:=4256) (j:=112) b4256 t4256 rfl
private theorem t4368 : rangeCheck (onLeaf checkPlane) 4368 112 = true := by decide +kernel
private theorem b4480 : rangeCheck (onLeaf checkPlane) 0 4480 = true := more (i:=4368) (j:=112) b4368 t4368 rfl
private theorem t4480 : rangeCheck (onLeaf checkPlane) 4480 112 = true := by decide +kernel
private theorem b4592 : rangeCheck (onLeaf checkPlane) 0 4592 = true := more (i:=4480) (j:=112) b4480 t4480 rfl
private theorem t4592 : rangeCheck (onLeaf checkPlane) 4592 112 = true := by decide +kernel
private theorem b4704 : rangeCheck (onLeaf checkPlane) 0 4704 = true := more (i:=4592) (j:=112) b4592 t4592 rfl
private theorem t4704 : rangeCheck (onLeaf checkPlane) 4704 112 = true := by decide +kernel
private theorem b4816 : rangeCheck (onLeaf checkPlane) 0 4816 = true := more (i:=4704) (j:=112) b4704 t4704 rfl
private theorem t4816 : rangeCheck (onLeaf checkPlane) 4816 112 = true := by decide +kernel
private theorem b4928 : rangeCheck (onLeaf checkPlane) 0 4928 = true := more (i:=4816) (j:=112) b4816 t4816 rfl
private theorem t4928 : rangeCheck (onLeaf checkPlane) 4928 112 = true := by decide +kernel
private theorem b5040 : rangeCheck (onLeaf checkPlane) 0 5040 = true := more (i:=4928) (j:=112) b4928 t4928 rfl
private theorem t5040 : rangeCheck (onLeaf checkPlane) 5040 112 = true := by decide +kernel
private theorem b5152 : rangeCheck (onLeaf checkPlane) 0 5152 = true := more (i:=5040) (j:=112) b5040 t5040 rfl
private theorem t5152 : rangeCheck (onLeaf checkPlane) 5152 112 = true := by decide +kernel
private theorem b5264 : rangeCheck (onLeaf checkPlane) 0 5264 = true := more (i:=5152) (j:=112) b5152 t5152 rfl
private theorem t5264 : rangeCheck (onLeaf checkPlane) 5264 112 = true := by decide +kernel
private theorem b5376 : rangeCheck (onLeaf checkPlane) 0 5376 = true := more (i:=5264) (j:=112) b5264 t5264 rfl
private theorem t5376 : rangeCheck (onLeaf checkPlane) 5376 112 = true := by decide +kernel
private theorem b5488 : rangeCheck (onLeaf checkPlane) 0 5488 = true := more (i:=5376) (j:=112) b5376 t5376 rfl
private theorem t5488 : rangeCheck (onLeaf checkPlane) 5488 112 = true := by decide +kernel
private theorem b5600 : rangeCheck (onLeaf checkPlane) 0 5600 = true := more (i:=5488) (j:=112) b5488 t5488 rfl
private theorem t5600 : rangeCheck (onLeaf checkPlane) 5600 112 = true := by decide +kernel
private theorem b5712 : rangeCheck (onLeaf checkPlane) 0 5712 = true := more (i:=5600) (j:=112) b5600 t5600 rfl
private theorem t5712 : rangeCheck (onLeaf checkPlane) 5712 112 = true := by decide +kernel
private theorem b5824 : rangeCheck (onLeaf checkPlane) 0 5824 = true := more (i:=5712) (j:=112) b5712 t5712 rfl
private theorem t5824 : rangeCheck (onLeaf checkPlane) 5824 112 = true := by decide +kernel
private theorem b5936 : rangeCheck (onLeaf checkPlane) 0 5936 = true := more (i:=5824) (j:=112) b5824 t5824 rfl
private theorem t5936 : rangeCheck (onLeaf checkPlane) 5936 112 = true := by decide +kernel
private theorem b6048 : rangeCheck (onLeaf checkPlane) 0 6048 = true := more (i:=5936) (j:=112) b5936 t5936 rfl
private theorem t6048 : rangeCheck (onLeaf checkPlane) 6048 112 = true := by decide +kernel
private theorem b6160 : rangeCheck (onLeaf checkPlane) 0 6160 = true := more (i:=6048) (j:=112) b6048 t6048 rfl
private theorem t6160 : rangeCheck (onLeaf checkPlane) 6160 112 = true := by decide +kernel
private theorem b6272 : rangeCheck (onLeaf checkPlane) 0 6272 = true := more (i:=6160) (j:=112) b6160 t6160 rfl
private theorem t6272 : rangeCheck (onLeaf checkPlane) 6272 112 = true := by decide +kernel
private theorem b6384 : rangeCheck (onLeaf checkPlane) 0 6384 = true := more (i:=6272) (j:=112) b6272 t6272 rfl
private theorem t6384 : rangeCheck (onLeaf checkPlane) 6384 112 = true := by decide +kernel
private theorem b6496 : rangeCheck (onLeaf checkPlane) 0 6496 = true := more (i:=6384) (j:=112) b6384 t6384 rfl
private theorem t6496 : rangeCheck (onLeaf checkPlane) 6496 112 = true := by decide +kernel
private theorem b6608 : rangeCheck (onLeaf checkPlane) 0 6608 = true := more (i:=6496) (j:=112) b6496 t6496 rfl
private theorem t6608 : rangeCheck (onLeaf checkPlane) 6608 112 = true := by decide +kernel
private theorem b6720 : rangeCheck (onLeaf checkPlane) 0 6720 = true := more (i:=6608) (j:=112) b6608 t6608 rfl
private theorem t6720 : rangeCheck (onLeaf checkPlane) 6720 112 = true := by decide +kernel
private theorem b6832 : rangeCheck (onLeaf checkPlane) 0 6832 = true := more (i:=6720) (j:=112) b6720 t6720 rfl
private theorem t6832 : rangeCheck (onLeaf checkPlane) 6832 112 = true := by decide +kernel
private theorem b6944 : rangeCheck (onLeaf checkPlane) 0 6944 = true := more (i:=6832) (j:=112) b6832 t6832 rfl
private theorem t6944 : rangeCheck (onLeaf checkPlane) 6944 112 = true := by decide +kernel
private theorem b7056 : rangeCheck (onLeaf checkPlane) 0 7056 = true := more (i:=6944) (j:=112) b6944 t6944 rfl
private theorem t7056 : rangeCheck (onLeaf checkPlane) 7056 112 = true := by decide +kernel
private theorem b7168 : rangeCheck (onLeaf checkPlane) 0 7168 = true := more (i:=7056) (j:=112) b7056 t7056 rfl
private theorem t7168 : rangeCheck (onLeaf checkPlane) 7168 112 = true := by decide +kernel
private theorem b7280 : rangeCheck (onLeaf checkPlane) 0 7280 = true := more (i:=7168) (j:=112) b7168 t7168 rfl
private theorem t7280 : rangeCheck (onLeaf checkPlane) 7280 112 = true := by decide +kernel
private theorem b7392 : rangeCheck (onLeaf checkPlane) 0 7392 = true := more (i:=7280) (j:=112) b7280 t7280 rfl
private theorem t7392 : rangeCheck (onLeaf checkPlane) 7392 112 = true := by decide +kernel
private theorem b7504 : rangeCheck (onLeaf checkPlane) 0 7504 = true := more (i:=7392) (j:=112) b7392 t7392 rfl
private theorem t7504 : rangeCheck (onLeaf checkPlane) 7504 112 = true := by decide +kernel
private theorem b7616 : rangeCheck (onLeaf checkPlane) 0 7616 = true := more (i:=7504) (j:=112) b7504 t7504 rfl
private theorem t7616 : rangeCheck (onLeaf checkPlane) 7616 112 = true := by decide +kernel
private theorem b7728 : rangeCheck (onLeaf checkPlane) 0 7728 = true := more (i:=7616) (j:=112) b7616 t7616 rfl
private theorem t7728 : rangeCheck (onLeaf checkPlane) 7728 112 = true := by decide +kernel
private theorem b7840 : rangeCheck (onLeaf checkPlane) 0 7840 = true := more (i:=7728) (j:=112) b7728 t7728 rfl
private theorem t7840 : rangeCheck (onLeaf checkPlane) 7840 112 = true := by decide +kernel
private theorem b7952 : rangeCheck (onLeaf checkPlane) 0 7952 = true := more (i:=7840) (j:=112) b7840 t7840 rfl
private theorem t7952 : rangeCheck (onLeaf checkPlane) 7952 112 = true := by decide +kernel
private theorem b8064 : rangeCheck (onLeaf checkPlane) 0 8064 = true := more (i:=7952) (j:=112) b7952 t7952 rfl
private theorem t8064 : rangeCheck (onLeaf checkPlane) 8064 112 = true := by decide +kernel
private theorem b8176 : rangeCheck (onLeaf checkPlane) 0 8176 = true := more (i:=8064) (j:=112) b8064 t8064 rfl
private theorem t8176 : rangeCheck (onLeaf checkPlane) 8176 112 = true := by decide +kernel
private theorem b8288 : rangeCheck (onLeaf checkPlane) 0 8288 = true := more (i:=8176) (j:=112) b8176 t8176 rfl
private theorem t8288 : rangeCheck (onLeaf checkPlane) 8288 112 = true := by decide +kernel
private theorem b8400 : rangeCheck (onLeaf checkPlane) 0 8400 = true := more (i:=8288) (j:=112) b8288 t8288 rfl
private theorem t8400 : rangeCheck (onLeaf checkPlane) 8400 112 = true := by decide +kernel
private theorem b8512 : rangeCheck (onLeaf checkPlane) 0 8512 = true := more (i:=8400) (j:=112) b8400 t8400 rfl
private theorem t8512 : rangeCheck (onLeaf checkPlane) 8512 112 = true := by decide +kernel
private theorem b8624 : rangeCheck (onLeaf checkPlane) 0 8624 = true := more (i:=8512) (j:=112) b8512 t8512 rfl
private theorem t8624 : rangeCheck (onLeaf checkPlane) 8624 112 = true := by decide +kernel
private theorem b8736 : rangeCheck (onLeaf checkPlane) 0 8736 = true := more (i:=8624) (j:=112) b8624 t8624 rfl
private theorem t8736 : rangeCheck (onLeaf checkPlane) 8736 112 = true := by decide +kernel
private theorem b8848 : rangeCheck (onLeaf checkPlane) 0 8848 = true := more (i:=8736) (j:=112) b8736 t8736 rfl
private theorem t8848 : rangeCheck (onLeaf checkPlane) 8848 112 = true := by decide +kernel
private theorem b8960 : rangeCheck (onLeaf checkPlane) 0 8960 = true := more (i:=8848) (j:=112) b8848 t8848 rfl
private theorem t8960 : rangeCheck (onLeaf checkPlane) 8960 112 = true := by decide +kernel
private theorem b9072 : rangeCheck (onLeaf checkPlane) 0 9072 = true := more (i:=8960) (j:=112) b8960 t8960 rfl
private theorem t9072 : rangeCheck (onLeaf checkPlane) 9072 112 = true := by decide +kernel
private theorem b9184 : rangeCheck (onLeaf checkPlane) 0 9184 = true := more (i:=9072) (j:=112) b9072 t9072 rfl
private theorem t9184 : rangeCheck (onLeaf checkPlane) 9184 112 = true := by decide +kernel
private theorem b9296 : rangeCheck (onLeaf checkPlane) 0 9296 = true := more (i:=9184) (j:=112) b9184 t9184 rfl
private theorem t9296 : rangeCheck (onLeaf checkPlane) 9296 112 = true := by decide +kernel
private theorem b9408 : rangeCheck (onLeaf checkPlane) 0 9408 = true := more (i:=9296) (j:=112) b9296 t9296 rfl
private theorem t9408 : rangeCheck (onLeaf checkPlane) 9408 112 = true := by decide +kernel
private theorem b9520 : rangeCheck (onLeaf checkPlane) 0 9520 = true := more (i:=9408) (j:=112) b9408 t9408 rfl
private theorem t9520 : rangeCheck (onLeaf checkPlane) 9520 112 = true := by decide +kernel
private theorem b9632 : rangeCheck (onLeaf checkPlane) 0 9632 = true := more (i:=9520) (j:=112) b9520 t9520 rfl
private theorem t9632 : rangeCheck (onLeaf checkPlane) 9632 112 = true := by decide +kernel
private theorem b9744 : rangeCheck (onLeaf checkPlane) 0 9744 = true := more (i:=9632) (j:=112) b9632 t9632 rfl
private theorem t9744 : rangeCheck (onLeaf checkPlane) 9744 112 = true := by decide +kernel
private theorem b9856 : rangeCheck (onLeaf checkPlane) 0 9856 = true := more (i:=9744) (j:=112) b9744 t9744 rfl
private theorem t9856 : rangeCheck (onLeaf checkPlane) 9856 112 = true := by decide +kernel
private theorem b9968 : rangeCheck (onLeaf checkPlane) 0 9968 = true := more (i:=9856) (j:=112) b9856 t9856 rfl
private theorem t9968 : rangeCheck (onLeaf checkPlane) 9968 112 = true := by decide +kernel
private theorem b10080 : rangeCheck (onLeaf checkPlane) 0 10080 = true := more (i:=9968) (j:=112) b9968 t9968 rfl
private theorem t10080 : rangeCheck (onLeaf checkPlane) 10080 112 = true := by decide +kernel
private theorem b10192 : rangeCheck (onLeaf checkPlane) 0 10192 = true := more (i:=10080) (j:=112) b10080 t10080 rfl
private theorem t10192 : rangeCheck (onLeaf checkPlane) 10192 112 = true := by decide +kernel
private theorem b10304 : rangeCheck (onLeaf checkPlane) 0 10304 = true := more (i:=10192) (j:=112) b10192 t10192 rfl
private theorem t10304 : rangeCheck (onLeaf checkPlane) 10304 112 = true := by decide +kernel
private theorem b10416 : rangeCheck (onLeaf checkPlane) 0 10416 = true := more (i:=10304) (j:=112) b10304 t10304 rfl
private theorem t10416 : rangeCheck (onLeaf checkPlane) 10416 112 = true := by decide +kernel
private theorem b10528 : rangeCheck (onLeaf checkPlane) 0 10528 = true := more (i:=10416) (j:=112) b10416 t10416 rfl
private theorem t10528 : rangeCheck (onLeaf checkPlane) 10528 112 = true := by decide +kernel
private theorem b10640 : rangeCheck (onLeaf checkPlane) 0 10640 = true := more (i:=10528) (j:=112) b10528 t10528 rfl
private theorem t10640 : rangeCheck (onLeaf checkPlane) 10640 112 = true := by decide +kernel
private theorem b10752 : rangeCheck (onLeaf checkPlane) 0 10752 = true := more (i:=10640) (j:=112) b10640 t10640 rfl
private theorem t10752 : rangeCheck (onLeaf checkPlane) 10752 112 = true := by decide +kernel
private theorem b10864 : rangeCheck (onLeaf checkPlane) 0 10864 = true := more (i:=10752) (j:=112) b10752 t10752 rfl
private theorem t10864 : rangeCheck (onLeaf checkPlane) 10864 112 = true := by decide +kernel
private theorem b10976 : rangeCheck (onLeaf checkPlane) 0 10976 = true := more (i:=10864) (j:=112) b10864 t10864 rfl
private theorem t10976 : rangeCheck (onLeaf checkPlane) 10976 112 = true := by decide +kernel
private theorem b11088 : rangeCheck (onLeaf checkPlane) 0 11088 = true := more (i:=10976) (j:=112) b10976 t10976 rfl
private theorem t11088 : rangeCheck (onLeaf checkPlane) 11088 112 = true := by decide +kernel
private theorem b11200 : rangeCheck (onLeaf checkPlane) 0 11200 = true := more (i:=11088) (j:=112) b11088 t11088 rfl
private theorem t11200 : rangeCheck (onLeaf checkPlane) 11200 112 = true := by decide +kernel
private theorem b11312 : rangeCheck (onLeaf checkPlane) 0 11312 = true := more (i:=11200) (j:=112) b11200 t11200 rfl
private theorem t11312 : rangeCheck (onLeaf checkPlane) 11312 112 = true := by decide +kernel
private theorem b11424 : rangeCheck (onLeaf checkPlane) 0 11424 = true := more (i:=11312) (j:=112) b11312 t11312 rfl
private theorem t11424 : rangeCheck (onLeaf checkPlane) 11424 112 = true := by decide +kernel
private theorem b11536 : rangeCheck (onLeaf checkPlane) 0 11536 = true := more (i:=11424) (j:=112) b11424 t11424 rfl
private theorem t11536 : rangeCheck (onLeaf checkPlane) 11536 112 = true := by decide +kernel
private theorem b11648 : rangeCheck (onLeaf checkPlane) 0 11648 = true := more (i:=11536) (j:=112) b11536 t11536 rfl
private theorem t11648 : rangeCheck (onLeaf checkPlane) 11648 112 = true := by decide +kernel
private theorem b11760 : rangeCheck (onLeaf checkPlane) 0 11760 = true := more (i:=11648) (j:=112) b11648 t11648 rfl
private theorem t11760 : rangeCheck (onLeaf checkPlane) 11760 112 = true := by decide +kernel
private theorem b11872 : rangeCheck (onLeaf checkPlane) 0 11872 = true := more (i:=11760) (j:=112) b11760 t11760 rfl
private theorem t11872 : rangeCheck (onLeaf checkPlane) 11872 112 = true := by decide +kernel
private theorem b11984 : rangeCheck (onLeaf checkPlane) 0 11984 = true := more (i:=11872) (j:=112) b11872 t11872 rfl
private theorem t11984 : rangeCheck (onLeaf checkPlane) 11984 112 = true := by decide +kernel
private theorem b12096 : rangeCheck (onLeaf checkPlane) 0 12096 = true := more (i:=11984) (j:=112) b11984 t11984 rfl
private theorem t12096 : rangeCheck (onLeaf checkPlane) 12096 112 = true := by decide +kernel
private theorem b12208 : rangeCheck (onLeaf checkPlane) 0 12208 = true := more (i:=12096) (j:=112) b12096 t12096 rfl
private theorem t12208 : rangeCheck (onLeaf checkPlane) 12208 112 = true := by decide +kernel
private theorem b12320 : rangeCheck (onLeaf checkPlane) 0 12320 = true := more (i:=12208) (j:=112) b12208 t12208 rfl
private theorem t12320 : rangeCheck (onLeaf checkPlane) 12320 112 = true := by decide +kernel
private theorem b12432 : rangeCheck (onLeaf checkPlane) 0 12432 = true := more (i:=12320) (j:=112) b12320 t12320 rfl
private theorem t12432 : rangeCheck (onLeaf checkPlane) 12432 112 = true := by decide +kernel
private theorem b12544 : rangeCheck (onLeaf checkPlane) 0 12544 = true := more (i:=12432) (j:=112) b12432 t12432 rfl
private theorem t12544 : rangeCheck (onLeaf checkPlane) 12544 112 = true := by decide +kernel
private theorem b12656 : rangeCheck (onLeaf checkPlane) 0 12656 = true := more (i:=12544) (j:=112) b12544 t12544 rfl
private theorem t12656 : rangeCheck (onLeaf checkPlane) 12656 112 = true := by decide +kernel
private theorem b12768 : rangeCheck (onLeaf checkPlane) 0 12768 = true := more (i:=12656) (j:=112) b12656 t12656 rfl
private theorem t12768 : rangeCheck (onLeaf checkPlane) 12768 112 = true := by decide +kernel
private theorem b12880 : rangeCheck (onLeaf checkPlane) 0 12880 = true := more (i:=12768) (j:=112) b12768 t12768 rfl
private theorem t12880 : rangeCheck (onLeaf checkPlane) 12880 112 = true := by decide +kernel
private theorem b12992 : rangeCheck (onLeaf checkPlane) 0 12992 = true := more (i:=12880) (j:=112) b12880 t12880 rfl
private theorem t12992 : rangeCheck (onLeaf checkPlane) 12992 112 = true := by decide +kernel
private theorem b13104 : rangeCheck (onLeaf checkPlane) 0 13104 = true := more (i:=12992) (j:=112) b12992 t12992 rfl
private theorem t13104 : rangeCheck (onLeaf checkPlane) 13104 112 = true := by decide +kernel
private theorem b13216 : rangeCheck (onLeaf checkPlane) 0 13216 = true := more (i:=13104) (j:=112) b13104 t13104 rfl
private theorem t13216 : rangeCheck (onLeaf checkPlane) 13216 112 = true := by decide +kernel
private theorem b13328 : rangeCheck (onLeaf checkPlane) 0 13328 = true := more (i:=13216) (j:=112) b13216 t13216 rfl
private theorem t13328 : rangeCheck (onLeaf checkPlane) 13328 112 = true := by decide +kernel
private theorem b13440 : rangeCheck (onLeaf checkPlane) 0 13440 = true := more (i:=13328) (j:=112) b13328 t13328 rfl
private theorem t13440 : rangeCheck (onLeaf checkPlane) 13440 112 = true := by decide +kernel
private theorem b13552 : rangeCheck (onLeaf checkPlane) 0 13552 = true := more (i:=13440) (j:=112) b13440 t13440 rfl
private theorem t13552 : rangeCheck (onLeaf checkPlane) 13552 112 = true := by decide +kernel
private theorem b13664 : rangeCheck (onLeaf checkPlane) 0 13664 = true := more (i:=13552) (j:=112) b13552 t13552 rfl
private theorem t13664 : rangeCheck (onLeaf checkPlane) 13664 112 = true := by decide +kernel
private theorem b13776 : rangeCheck (onLeaf checkPlane) 0 13776 = true := more (i:=13664) (j:=112) b13664 t13664 rfl
private theorem t13776 : rangeCheck (onLeaf checkPlane) 13776 112 = true := by decide +kernel
private theorem b13888 : rangeCheck (onLeaf checkPlane) 0 13888 = true := more (i:=13776) (j:=112) b13776 t13776 rfl
private theorem t13888 : rangeCheck (onLeaf checkPlane) 13888 112 = true := by decide +kernel
private theorem b14000 : rangeCheck (onLeaf checkPlane) 0 14000 = true := more (i:=13888) (j:=112) b13888 t13888 rfl
private theorem t14000 : rangeCheck (onLeaf checkPlane) 14000 112 = true := by decide +kernel
private theorem b14112 : rangeCheck (onLeaf checkPlane) 0 14112 = true := more (i:=14000) (j:=112) b14000 t14000 rfl
private theorem t14112 : rangeCheck (onLeaf checkPlane) 14112 112 = true := by decide +kernel
private theorem b14224 : rangeCheck (onLeaf checkPlane) 0 14224 = true := more (i:=14112) (j:=112) b14112 t14112 rfl
private theorem t14224 : rangeCheck (onLeaf checkPlane) 14224 112 = true := by decide +kernel
private theorem b14336 : rangeCheck (onLeaf checkPlane) 0 14336 = true := more (i:=14224) (j:=112) b14224 t14224 rfl
private theorem t14336 : rangeCheck (onLeaf checkPlane) 14336 112 = true := by decide +kernel
private theorem b14448 : rangeCheck (onLeaf checkPlane) 0 14448 = true := more (i:=14336) (j:=112) b14336 t14336 rfl
private theorem t14448 : rangeCheck (onLeaf checkPlane) 14448 112 = true := by decide +kernel
private theorem b14560 : rangeCheck (onLeaf checkPlane) 0 14560 = true := more (i:=14448) (j:=112) b14448 t14448 rfl
private theorem t14560 : rangeCheck (onLeaf checkPlane) 14560 112 = true := by decide +kernel
private theorem b14672 : rangeCheck (onLeaf checkPlane) 0 14672 = true := more (i:=14560) (j:=112) b14560 t14560 rfl
private theorem t14672 : rangeCheck (onLeaf checkPlane) 14672 112 = true := by decide +kernel
private theorem b14784 : rangeCheck (onLeaf checkPlane) 0 14784 = true := more (i:=14672) (j:=112) b14672 t14672 rfl
private theorem t14784 : rangeCheck (onLeaf checkPlane) 14784 112 = true := by decide +kernel
private theorem b14896 : rangeCheck (onLeaf checkPlane) 0 14896 = true := more (i:=14784) (j:=112) b14784 t14784 rfl
private theorem t14896 : rangeCheck (onLeaf checkPlane) 14896 112 = true := by decide +kernel
private theorem b15008 : rangeCheck (onLeaf checkPlane) 0 15008 = true := more (i:=14896) (j:=112) b14896 t14896 rfl
private theorem t15008 : rangeCheck (onLeaf checkPlane) 15008 112 = true := by decide +kernel
private theorem b15120 : rangeCheck (onLeaf checkPlane) 0 15120 = true := more (i:=15008) (j:=112) b15008 t15008 rfl
private theorem t15120 : rangeCheck (onLeaf checkPlane) 15120 112 = true := by decide +kernel
private theorem b15232 : rangeCheck (onLeaf checkPlane) 0 15232 = true := more (i:=15120) (j:=112) b15120 t15120 rfl
private theorem t15232 : rangeCheck (onLeaf checkPlane) 15232 112 = true := by decide +kernel
private theorem b15344 : rangeCheck (onLeaf checkPlane) 0 15344 = true := more (i:=15232) (j:=112) b15232 t15232 rfl
private theorem t15344 : rangeCheck (onLeaf checkPlane) 15344 112 = true := by decide +kernel
private theorem b15456 : rangeCheck (onLeaf checkPlane) 0 15456 = true := more (i:=15344) (j:=112) b15344 t15344 rfl
private theorem t15456 : rangeCheck (onLeaf checkPlane) 15456 112 = true := by decide +kernel
private theorem b15568 : rangeCheck (onLeaf checkPlane) 0 15568 = true := more (i:=15456) (j:=112) b15456 t15456 rfl
private theorem t15568 : rangeCheck (onLeaf checkPlane) 15568 112 = true := by decide +kernel
private theorem b15680 : rangeCheck (onLeaf checkPlane) 0 15680 = true := more (i:=15568) (j:=112) b15568 t15568 rfl
private theorem t15680 : rangeCheck (onLeaf checkPlane) 15680 112 = true := by decide +kernel
private theorem b15792 : rangeCheck (onLeaf checkPlane) 0 15792 = true := more (i:=15680) (j:=112) b15680 t15680 rfl
private theorem t15792 : rangeCheck (onLeaf checkPlane) 15792 112 = true := by decide +kernel
private theorem b15904 : rangeCheck (onLeaf checkPlane) 0 15904 = true := more (i:=15792) (j:=112) b15792 t15792 rfl
private theorem t15904 : rangeCheck (onLeaf checkPlane) 15904 112 = true := by decide +kernel
private theorem b16016 : rangeCheck (onLeaf checkPlane) 0 16016 = true := more (i:=15904) (j:=112) b15904 t15904 rfl
private theorem t16016 : rangeCheck (onLeaf checkPlane) 16016 112 = true := by decide +kernel
private theorem b16128 : rangeCheck (onLeaf checkPlane) 0 16128 = true := more (i:=16016) (j:=112) b16016 t16016 rfl
private theorem t16128 : rangeCheck (onLeaf checkPlane) 16128 112 = true := by decide +kernel
private theorem b16240 : rangeCheck (onLeaf checkPlane) 0 16240 = true := more (i:=16128) (j:=112) b16128 t16128 rfl
private theorem t16240 : rangeCheck (onLeaf checkPlane) 16240 112 = true := by decide +kernel
private theorem b16352 : rangeCheck (onLeaf checkPlane) 0 16352 = true := more (i:=16240) (j:=112) b16240 t16240 rfl
private theorem t16352 : rangeCheck (onLeaf checkPlane) 16352 112 = true := by decide +kernel
private theorem b16464 : rangeCheck (onLeaf checkPlane) 0 16464 = true := more (i:=16352) (j:=112) b16352 t16352 rfl
private theorem t16464 : rangeCheck (onLeaf checkPlane) 16464 112 = true := by decide +kernel
private theorem b16576 : rangeCheck (onLeaf checkPlane) 0 16576 = true := more (i:=16464) (j:=112) b16464 t16464 rfl
private theorem t16576 : rangeCheck (onLeaf checkPlane) 16576 112 = true := by decide +kernel
private theorem b16688 : rangeCheck (onLeaf checkPlane) 0 16688 = true := more (i:=16576) (j:=112) b16576 t16576 rfl
private theorem t16688 : rangeCheck (onLeaf checkPlane) 16688 112 = true := by decide +kernel
private theorem b16800 : rangeCheck (onLeaf checkPlane) 0 16800 = true := more (i:=16688) (j:=112) b16688 t16688 rfl
private theorem t16800 : rangeCheck (onLeaf checkPlane) 16800 112 = true := by decide +kernel
private theorem b16912 : rangeCheck (onLeaf checkPlane) 0 16912 = true := more (i:=16800) (j:=112) b16800 t16800 rfl
private theorem t16912 : rangeCheck (onLeaf checkPlane) 16912 112 = true := by decide +kernel
private theorem b17024 : rangeCheck (onLeaf checkPlane) 0 17024 = true := more (i:=16912) (j:=112) b16912 t16912 rfl
private theorem t17024 : rangeCheck (onLeaf checkPlane) 17024 112 = true := by decide +kernel
private theorem b17136 : rangeCheck (onLeaf checkPlane) 0 17136 = true := more (i:=17024) (j:=112) b17024 t17024 rfl
private theorem t17136 : rangeCheck (onLeaf checkPlane) 17136 112 = true := by decide +kernel
private theorem b17248 : rangeCheck (onLeaf checkPlane) 0 17248 = true := more (i:=17136) (j:=112) b17136 t17136 rfl
private theorem t17248 : rangeCheck (onLeaf checkPlane) 17248 112 = true := by decide +kernel
private theorem b17360 : rangeCheck (onLeaf checkPlane) 0 17360 = true := more (i:=17248) (j:=112) b17248 t17248 rfl
private theorem t17360 : rangeCheck (onLeaf checkPlane) 17360 112 = true := by decide +kernel
private theorem b17472 : rangeCheck (onLeaf checkPlane) 0 17472 = true := more (i:=17360) (j:=112) b17360 t17360 rfl
private theorem t17472 : rangeCheck (onLeaf checkPlane) 17472 112 = true := by decide +kernel
private theorem b17584 : rangeCheck (onLeaf checkPlane) 0 17584 = true := more (i:=17472) (j:=112) b17472 t17472 rfl
private theorem t17584 : rangeCheck (onLeaf checkPlane) 17584 112 = true := by decide +kernel
private theorem b17696 : rangeCheck (onLeaf checkPlane) 0 17696 = true := more (i:=17584) (j:=112) b17584 t17584 rfl
private theorem t17696 : rangeCheck (onLeaf checkPlane) 17696 112 = true := by decide +kernel
private theorem b17808 : rangeCheck (onLeaf checkPlane) 0 17808 = true := more (i:=17696) (j:=112) b17696 t17696 rfl
private theorem t17808 : rangeCheck (onLeaf checkPlane) 17808 112 = true := by decide +kernel
private theorem b17920 : rangeCheck (onLeaf checkPlane) 0 17920 = true := more (i:=17808) (j:=112) b17808 t17808 rfl
private theorem t17920 : rangeCheck (onLeaf checkPlane) 17920 112 = true := by decide +kernel
private theorem b18032 : rangeCheck (onLeaf checkPlane) 0 18032 = true := more (i:=17920) (j:=112) b17920 t17920 rfl
private theorem t18032 : rangeCheck (onLeaf checkPlane) 18032 112 = true := by decide +kernel
private theorem b18144 : rangeCheck (onLeaf checkPlane) 0 18144 = true := more (i:=18032) (j:=112) b18032 t18032 rfl
private theorem t18144 : rangeCheck (onLeaf checkPlane) 18144 112 = true := by decide +kernel
private theorem b18256 : rangeCheck (onLeaf checkPlane) 0 18256 = true := more (i:=18144) (j:=112) b18144 t18144 rfl
private theorem t18256 : rangeCheck (onLeaf checkPlane) 18256 112 = true := by decide +kernel
private theorem b18368 : rangeCheck (onLeaf checkPlane) 0 18368 = true := more (i:=18256) (j:=112) b18256 t18256 rfl
private theorem t18368 : rangeCheck (onLeaf checkPlane) 18368 112 = true := by decide +kernel
private theorem b18480 : rangeCheck (onLeaf checkPlane) 0 18480 = true := more (i:=18368) (j:=112) b18368 t18368 rfl
private theorem t18480 : rangeCheck (onLeaf checkPlane) 18480 112 = true := by decide +kernel
private theorem b18592 : rangeCheck (onLeaf checkPlane) 0 18592 = true := more (i:=18480) (j:=112) b18480 t18480 rfl
private theorem t18592 : rangeCheck (onLeaf checkPlane) 18592 112 = true := by decide +kernel
private theorem b18704 : rangeCheck (onLeaf checkPlane) 0 18704 = true := more (i:=18592) (j:=112) b18592 t18592 rfl
private theorem t18704 : rangeCheck (onLeaf checkPlane) 18704 112 = true := by decide +kernel
private theorem b18816 : rangeCheck (onLeaf checkPlane) 0 18816 = true := more (i:=18704) (j:=112) b18704 t18704 rfl
private theorem t18816 : rangeCheck (onLeaf checkPlane) 18816 112 = true := by decide +kernel
private theorem b18928 : rangeCheck (onLeaf checkPlane) 0 18928 = true := more (i:=18816) (j:=112) b18816 t18816 rfl
private theorem t18928 : rangeCheck (onLeaf checkPlane) 18928 112 = true := by decide +kernel
private theorem b19040 : rangeCheck (onLeaf checkPlane) 0 19040 = true := more (i:=18928) (j:=112) b18928 t18928 rfl
private theorem t19040 : rangeCheck (onLeaf checkPlane) 19040 112 = true := by decide +kernel
private theorem b19152 : rangeCheck (onLeaf checkPlane) 0 19152 = true := more (i:=19040) (j:=112) b19040 t19040 rfl
private theorem t19152 : rangeCheck (onLeaf checkPlane) 19152 112 = true := by decide +kernel
private theorem b19264 : rangeCheck (onLeaf checkPlane) 0 19264 = true := more (i:=19152) (j:=112) b19152 t19152 rfl
private theorem t19264 : rangeCheck (onLeaf checkPlane) 19264 112 = true := by decide +kernel
private theorem b19376 : rangeCheck (onLeaf checkPlane) 0 19376 = true := more (i:=19264) (j:=112) b19264 t19264 rfl
private theorem t19376 : rangeCheck (onLeaf checkPlane) 19376 112 = true := by decide +kernel
private theorem b19488 : rangeCheck (onLeaf checkPlane) 0 19488 = true := more (i:=19376) (j:=112) b19376 t19376 rfl
private theorem t19488 : rangeCheck (onLeaf checkPlane) 19488 112 = true := by decide +kernel
private theorem b19600 : rangeCheck (onLeaf checkPlane) 0 19600 = true := more (i:=19488) (j:=112) b19488 t19488 rfl
private theorem t19600 : rangeCheck (onLeaf checkPlane) 19600 112 = true := by decide +kernel
private theorem b19712 : rangeCheck (onLeaf checkPlane) 0 19712 = true := more (i:=19600) (j:=112) b19600 t19600 rfl
private theorem t19712 : rangeCheck (onLeaf checkPlane) 19712 112 = true := by decide +kernel
private theorem b19824 : rangeCheck (onLeaf checkPlane) 0 19824 = true := more (i:=19712) (j:=112) b19712 t19712 rfl
private theorem t19824 : rangeCheck (onLeaf checkPlane) 19824 112 = true := by decide +kernel
private theorem b19936 : rangeCheck (onLeaf checkPlane) 0 19936 = true := more (i:=19824) (j:=112) b19824 t19824 rfl
private theorem t19936 : rangeCheck (onLeaf checkPlane) 19936 112 = true := by decide +kernel
private theorem b20048 : rangeCheck (onLeaf checkPlane) 0 20048 = true := more (i:=19936) (j:=112) b19936 t19936 rfl
private theorem t20048 : rangeCheck (onLeaf checkPlane) 20048 112 = true := by decide +kernel
private theorem b20160 : rangeCheck (onLeaf checkPlane) 0 20160 = true := more (i:=20048) (j:=112) b20048 t20048 rfl
private theorem t20160 : rangeCheck (onLeaf checkPlane) 20160 112 = true := by decide +kernel
private theorem b20272 : rangeCheck (onLeaf checkPlane) 0 20272 = true := more (i:=20160) (j:=112) b20160 t20160 rfl
private theorem t20272 : rangeCheck (onLeaf checkPlane) 20272 112 = true := by decide +kernel
private theorem b20384 : rangeCheck (onLeaf checkPlane) 0 20384 = true := more (i:=20272) (j:=112) b20272 t20272 rfl
private theorem t20384 : rangeCheck (onLeaf checkPlane) 20384 112 = true := by decide +kernel
private theorem b20496 : rangeCheck (onLeaf checkPlane) 0 20496 = true := more (i:=20384) (j:=112) b20384 t20384 rfl
private theorem t20496 : rangeCheck (onLeaf checkPlane) 20496 112 = true := by decide +kernel
private theorem b20608 : rangeCheck (onLeaf checkPlane) 0 20608 = true := more (i:=20496) (j:=112) b20496 t20496 rfl
private theorem t20608 : rangeCheck (onLeaf checkPlane) 20608 112 = true := by decide +kernel
private theorem b20720 : rangeCheck (onLeaf checkPlane) 0 20720 = true := more (i:=20608) (j:=112) b20608 t20608 rfl
private theorem t20720 : rangeCheck (onLeaf checkPlane) 20720 112 = true := by decide +kernel
private theorem b20832 : rangeCheck (onLeaf checkPlane) 0 20832 = true := more (i:=20720) (j:=112) b20720 t20720 rfl
private theorem t20832 : rangeCheck (onLeaf checkPlane) 20832 112 = true := by decide +kernel
private theorem b20944 : rangeCheck (onLeaf checkPlane) 0 20944 = true := more (i:=20832) (j:=112) b20832 t20832 rfl
private theorem t20944 : rangeCheck (onLeaf checkPlane) 20944 112 = true := by decide +kernel
private theorem b21056 : rangeCheck (onLeaf checkPlane) 0 21056 = true := more (i:=20944) (j:=112) b20944 t20944 rfl
private theorem t21056 : rangeCheck (onLeaf checkPlane) 21056 112 = true := by decide +kernel
private theorem b21168 : rangeCheck (onLeaf checkPlane) 0 21168 = true := more (i:=21056) (j:=112) b21056 t21056 rfl
private theorem t21168 : rangeCheck (onLeaf checkPlane) 21168 112 = true := by decide +kernel
private theorem b21280 : rangeCheck (onLeaf checkPlane) 0 21280 = true := more (i:=21168) (j:=112) b21168 t21168 rfl
private theorem t21280 : rangeCheck (onLeaf checkPlane) 21280 112 = true := by decide +kernel
private theorem b21392 : rangeCheck (onLeaf checkPlane) 0 21392 = true := more (i:=21280) (j:=112) b21280 t21280 rfl
private theorem t21392 : rangeCheck (onLeaf checkPlane) 21392 112 = true := by decide +kernel
private theorem b21504 : rangeCheck (onLeaf checkPlane) 0 21504 = true := more (i:=21392) (j:=112) b21392 t21392 rfl
private theorem t21504 : rangeCheck (onLeaf checkPlane) 21504 112 = true := by decide +kernel
private theorem b21616 : rangeCheck (onLeaf checkPlane) 0 21616 = true := more (i:=21504) (j:=112) b21504 t21504 rfl
private theorem t21616 : rangeCheck (onLeaf checkPlane) 21616 112 = true := by decide +kernel
private theorem b21728 : rangeCheck (onLeaf checkPlane) 0 21728 = true := more (i:=21616) (j:=112) b21616 t21616 rfl
private theorem t21728 : rangeCheck (onLeaf checkPlane) 21728 112 = true := by decide +kernel
private theorem b21840 : rangeCheck (onLeaf checkPlane) 0 21840 = true := more (i:=21728) (j:=112) b21728 t21728 rfl
private theorem t21840 : rangeCheck (onLeaf checkPlane) 21840 112 = true := by decide +kernel
private theorem b21952 : rangeCheck (onLeaf checkPlane) 0 21952 = true := more (i:=21840) (j:=112) b21840 t21840 rfl
private theorem t21952 : rangeCheck (onLeaf checkPlane) 21952 112 = true := by decide +kernel
private theorem b22064 : rangeCheck (onLeaf checkPlane) 0 22064 = true := more (i:=21952) (j:=112) b21952 t21952 rfl
private theorem t22064 : rangeCheck (onLeaf checkPlane) 22064 112 = true := by decide +kernel
private theorem b22176 : rangeCheck (onLeaf checkPlane) 0 22176 = true := more (i:=22064) (j:=112) b22064 t22064 rfl
private theorem t22176 : rangeCheck (onLeaf checkPlane) 22176 112 = true := by decide +kernel
private theorem b22288 : rangeCheck (onLeaf checkPlane) 0 22288 = true := more (i:=22176) (j:=112) b22176 t22176 rfl
private theorem t22288 : rangeCheck (onLeaf checkPlane) 22288 112 = true := by decide +kernel
private theorem b22400 : rangeCheck (onLeaf checkPlane) 0 22400 = true := more (i:=22288) (j:=112) b22288 t22288 rfl
private theorem t22400 : rangeCheck (onLeaf checkPlane) 22400 112 = true := by decide +kernel
private theorem b22512 : rangeCheck (onLeaf checkPlane) 0 22512 = true := more (i:=22400) (j:=112) b22400 t22400 rfl
private theorem t22512 : rangeCheck (onLeaf checkPlane) 22512 112 = true := by decide +kernel
private theorem b22624 : rangeCheck (onLeaf checkPlane) 0 22624 = true := more (i:=22512) (j:=112) b22512 t22512 rfl
private theorem t22624 : rangeCheck (onLeaf checkPlane) 22624 112 = true := by decide +kernel
private theorem b22736 : rangeCheck (onLeaf checkPlane) 0 22736 = true := more (i:=22624) (j:=112) b22624 t22624 rfl
private theorem t22736 : rangeCheck (onLeaf checkPlane) 22736 112 = true := by decide +kernel
private theorem b22848 : rangeCheck (onLeaf checkPlane) 0 22848 = true := more (i:=22736) (j:=112) b22736 t22736 rfl
private theorem t22848 : rangeCheck (onLeaf checkPlane) 22848 112 = true := by decide +kernel
private theorem b22960 : rangeCheck (onLeaf checkPlane) 0 22960 = true := more (i:=22848) (j:=112) b22848 t22848 rfl
private theorem t22960 : rangeCheck (onLeaf checkPlane) 22960 112 = true := by decide +kernel
private theorem b23072 : rangeCheck (onLeaf checkPlane) 0 23072 = true := more (i:=22960) (j:=112) b22960 t22960 rfl
private theorem t23072 : rangeCheck (onLeaf checkPlane) 23072 112 = true := by decide +kernel
private theorem b23184 : rangeCheck (onLeaf checkPlane) 0 23184 = true := more (i:=23072) (j:=112) b23072 t23072 rfl
private theorem t23184 : rangeCheck (onLeaf checkPlane) 23184 112 = true := by decide +kernel
private theorem b23296 : rangeCheck (onLeaf checkPlane) 0 23296 = true := more (i:=23184) (j:=112) b23184 t23184 rfl
private theorem t23296 : rangeCheck (onLeaf checkPlane) 23296 112 = true := by decide +kernel
private theorem b23408 : rangeCheck (onLeaf checkPlane) 0 23408 = true := more (i:=23296) (j:=112) b23296 t23296 rfl
private theorem t23408 : rangeCheck (onLeaf checkPlane) 23408 112 = true := by decide +kernel
private theorem b23520 : rangeCheck (onLeaf checkPlane) 0 23520 = true := more (i:=23408) (j:=112) b23408 t23408 rfl
private theorem t23520 : rangeCheck (onLeaf checkPlane) 23520 112 = true := by decide +kernel
private theorem b23632 : rangeCheck (onLeaf checkPlane) 0 23632 = true := more (i:=23520) (j:=112) b23520 t23520 rfl
private theorem t23632 : rangeCheck (onLeaf checkPlane) 23632 112 = true := by decide +kernel
private theorem b23744 : rangeCheck (onLeaf checkPlane) 0 23744 = true := more (i:=23632) (j:=112) b23632 t23632 rfl
private theorem t23744 : rangeCheck (onLeaf checkPlane) 23744 112 = true := by decide +kernel
private theorem b23856 : rangeCheck (onLeaf checkPlane) 0 23856 = true := more (i:=23744) (j:=112) b23744 t23744 rfl
private theorem t23856 : rangeCheck (onLeaf checkPlane) 23856 112 = true := by decide +kernel
private theorem b23968 : rangeCheck (onLeaf checkPlane) 0 23968 = true := more (i:=23856) (j:=112) b23856 t23856 rfl
private theorem t23968 : rangeCheck (onLeaf checkPlane) 23968 112 = true := by decide +kernel
private theorem b24080 : rangeCheck (onLeaf checkPlane) 0 24080 = true := more (i:=23968) (j:=112) b23968 t23968 rfl
private theorem t24080 : rangeCheck (onLeaf checkPlane) 24080 112 = true := by decide +kernel
private theorem b24192 : rangeCheck (onLeaf checkPlane) 0 24192 = true := more (i:=24080) (j:=112) b24080 t24080 rfl
private theorem t24192 : rangeCheck (onLeaf checkPlane) 24192 112 = true := by decide +kernel
private theorem b24304 : rangeCheck (onLeaf checkPlane) 0 24304 = true := more (i:=24192) (j:=112) b24192 t24192 rfl
private theorem t24304 : rangeCheck (onLeaf checkPlane) 24304 112 = true := by decide +kernel
private theorem b24416 : rangeCheck (onLeaf checkPlane) 0 24416 = true := more (i:=24304) (j:=112) b24304 t24304 rfl
private theorem t24416 : rangeCheck (onLeaf checkPlane) 24416 112 = true := by decide +kernel
private theorem b24528 : rangeCheck (onLeaf checkPlane) 0 24528 = true := more (i:=24416) (j:=112) b24416 t24416 rfl
private theorem t24528 : rangeCheck (onLeaf checkPlane) 24528 112 = true := by decide +kernel
private theorem b24640 : rangeCheck (onLeaf checkPlane) 0 24640 = true := more (i:=24528) (j:=112) b24528 t24528 rfl
private theorem t24640 : rangeCheck (onLeaf checkPlane) 24640 112 = true := by decide +kernel
private theorem b24752 : rangeCheck (onLeaf checkPlane) 0 24752 = true := more (i:=24640) (j:=112) b24640 t24640 rfl
private theorem t24752 : rangeCheck (onLeaf checkPlane) 24752 112 = true := by decide +kernel
private theorem b24864 : rangeCheck (onLeaf checkPlane) 0 24864 = true := more (i:=24752) (j:=112) b24752 t24752 rfl
private theorem t24864 : rangeCheck (onLeaf checkPlane) 24864 112 = true := by decide +kernel
private theorem b24976 : rangeCheck (onLeaf checkPlane) 0 24976 = true := more (i:=24864) (j:=112) b24864 t24864 rfl
private theorem t24976 : rangeCheck (onLeaf checkPlane) 24976 112 = true := by decide +kernel
private theorem b25088 : rangeCheck (onLeaf checkPlane) 0 25088 = true := more (i:=24976) (j:=112) b24976 t24976 rfl
private theorem t25088 : rangeCheck (onLeaf checkPlane) 25088 112 = true := by decide +kernel
private theorem b25200 : rangeCheck (onLeaf checkPlane) 0 25200 = true := more (i:=25088) (j:=112) b25088 t25088 rfl
private theorem t25200 : rangeCheck (onLeaf checkPlane) 25200 112 = true := by decide +kernel
private theorem b25312 : rangeCheck (onLeaf checkPlane) 0 25312 = true := more (i:=25200) (j:=112) b25200 t25200 rfl
private theorem t25312 : rangeCheck (onLeaf checkPlane) 25312 112 = true := by decide +kernel
private theorem b25424 : rangeCheck (onLeaf checkPlane) 0 25424 = true := more (i:=25312) (j:=112) b25312 t25312 rfl
private theorem t25424 : rangeCheck (onLeaf checkPlane) 25424 112 = true := by decide +kernel
private theorem b25536 : rangeCheck (onLeaf checkPlane) 0 25536 = true := more (i:=25424) (j:=112) b25424 t25424 rfl
private theorem t25536 : rangeCheck (onLeaf checkPlane) 25536 112 = true := by decide +kernel
private theorem b25648 : rangeCheck (onLeaf checkPlane) 0 25648 = true := more (i:=25536) (j:=112) b25536 t25536 rfl
private theorem t25648 : rangeCheck (onLeaf checkPlane) 25648 112 = true := by decide +kernel
private theorem b25760 : rangeCheck (onLeaf checkPlane) 0 25760 = true := more (i:=25648) (j:=112) b25648 t25648 rfl
private theorem t25760 : rangeCheck (onLeaf checkPlane) 25760 112 = true := by decide +kernel
private theorem b25872 : rangeCheck (onLeaf checkPlane) 0 25872 = true := more (i:=25760) (j:=112) b25760 t25760 rfl
private theorem t25872 : rangeCheck (onLeaf checkPlane) 25872 112 = true := by decide +kernel
private theorem b25984 : rangeCheck (onLeaf checkPlane) 0 25984 = true := more (i:=25872) (j:=112) b25872 t25872 rfl
private theorem t25984 : rangeCheck (onLeaf checkPlane) 25984 112 = true := by decide +kernel
private theorem b26096 : rangeCheck (onLeaf checkPlane) 0 26096 = true := more (i:=25984) (j:=112) b25984 t25984 rfl
private theorem t26096 : rangeCheck (onLeaf checkPlane) 26096 112 = true := by decide +kernel
private theorem b26208 : rangeCheck (onLeaf checkPlane) 0 26208 = true := more (i:=26096) (j:=112) b26096 t26096 rfl
private theorem t26208 : rangeCheck (onLeaf checkPlane) 26208 112 = true := by decide +kernel
private theorem b26320 : rangeCheck (onLeaf checkPlane) 0 26320 = true := more (i:=26208) (j:=112) b26208 t26208 rfl
private theorem t26320 : rangeCheck (onLeaf checkPlane) 26320 112 = true := by decide +kernel
private theorem b26432 : rangeCheck (onLeaf checkPlane) 0 26432 = true := more (i:=26320) (j:=112) b26320 t26320 rfl
private theorem t26432 : rangeCheck (onLeaf checkPlane) 26432 112 = true := by decide +kernel
private theorem b26544 : rangeCheck (onLeaf checkPlane) 0 26544 = true := more (i:=26432) (j:=112) b26432 t26432 rfl
private theorem t26544 : rangeCheck (onLeaf checkPlane) 26544 112 = true := by decide +kernel
private theorem b26656 : rangeCheck (onLeaf checkPlane) 0 26656 = true := more (i:=26544) (j:=112) b26544 t26544 rfl
private theorem t26656 : rangeCheck (onLeaf checkPlane) 26656 112 = true := by decide +kernel
private theorem b26768 : rangeCheck (onLeaf checkPlane) 0 26768 = true := more (i:=26656) (j:=112) b26656 t26656 rfl
private theorem t26768 : rangeCheck (onLeaf checkPlane) 26768 112 = true := by decide +kernel
private theorem b26880 : rangeCheck (onLeaf checkPlane) 0 26880 = true := more (i:=26768) (j:=112) b26768 t26768 rfl
private theorem t26880 : rangeCheck (onLeaf checkPlane) 26880 112 = true := by decide +kernel
private theorem b26992 : rangeCheck (onLeaf checkPlane) 0 26992 = true := more (i:=26880) (j:=112) b26880 t26880 rfl
private theorem t26992 : rangeCheck (onLeaf checkPlane) 26992 112 = true := by decide +kernel
private theorem b27104 : rangeCheck (onLeaf checkPlane) 0 27104 = true := more (i:=26992) (j:=112) b26992 t26992 rfl
private theorem t27104 : rangeCheck (onLeaf checkPlane) 27104 112 = true := by decide +kernel
private theorem b27216 : rangeCheck (onLeaf checkPlane) 0 27216 = true := more (i:=27104) (j:=112) b27104 t27104 rfl
private theorem t27216 : rangeCheck (onLeaf checkPlane) 27216 112 = true := by decide +kernel
private theorem b27328 : rangeCheck (onLeaf checkPlane) 0 27328 = true := more (i:=27216) (j:=112) b27216 t27216 rfl
private theorem t27328 : rangeCheck (onLeaf checkPlane) 27328 112 = true := by decide +kernel
private theorem b27440 : rangeCheck (onLeaf checkPlane) 0 27440 = true := more (i:=27328) (j:=112) b27328 t27328 rfl
private theorem t27440 : rangeCheck (onLeaf checkPlane) 27440 112 = true := by decide +kernel
private theorem b27552 : rangeCheck (onLeaf checkPlane) 0 27552 = true := more (i:=27440) (j:=112) b27440 t27440 rfl
private theorem t27552 : rangeCheck (onLeaf checkPlane) 27552 112 = true := by decide +kernel
private theorem b27664 : rangeCheck (onLeaf checkPlane) 0 27664 = true := more (i:=27552) (j:=112) b27552 t27552 rfl
private theorem t27664 : rangeCheck (onLeaf checkPlane) 27664 112 = true := by decide +kernel
private theorem b27776 : rangeCheck (onLeaf checkPlane) 0 27776 = true := more (i:=27664) (j:=112) b27664 t27664 rfl
private theorem t27776 : rangeCheck (onLeaf checkPlane) 27776 112 = true := by decide +kernel
private theorem b27888 : rangeCheck (onLeaf checkPlane) 0 27888 = true := more (i:=27776) (j:=112) b27776 t27776 rfl
private theorem t27888 : rangeCheck (onLeaf checkPlane) 27888 112 = true := by decide +kernel
private theorem b28000 : rangeCheck (onLeaf checkPlane) 0 28000 = true := more (i:=27888) (j:=112) b27888 t27888 rfl
private theorem t28000 : rangeCheck (onLeaf checkPlane) 28000 112 = true := by decide +kernel
private theorem b28112 : rangeCheck (onLeaf checkPlane) 0 28112 = true := more (i:=28000) (j:=112) b28000 t28000 rfl
private theorem t28112 : rangeCheck (onLeaf checkPlane) 28112 112 = true := by decide +kernel
private theorem b28224 : rangeCheck (onLeaf checkPlane) 0 28224 = true := more (i:=28112) (j:=112) b28112 t28112 rfl
private theorem t28224 : rangeCheck (onLeaf checkPlane) 28224 112 = true := by decide +kernel
private theorem b28336 : rangeCheck (onLeaf checkPlane) 0 28336 = true := more (i:=28224) (j:=112) b28224 t28224 rfl
private theorem t28336 : rangeCheck (onLeaf checkPlane) 28336 112 = true := by decide +kernel
private theorem b28448 : rangeCheck (onLeaf checkPlane) 0 28448 = true := more (i:=28336) (j:=112) b28336 t28336 rfl
private theorem t28448 : rangeCheck (onLeaf checkPlane) 28448 112 = true := by decide +kernel
private theorem b28560 : rangeCheck (onLeaf checkPlane) 0 28560 = true := more (i:=28448) (j:=112) b28448 t28448 rfl
private theorem t28560 : rangeCheck (onLeaf checkPlane) 28560 112 = true := by decide +kernel
private theorem b28672 : rangeCheck (onLeaf checkPlane) 0 28672 = true := more (i:=28560) (j:=112) b28560 t28560 rfl
private theorem t28672 : rangeCheck (onLeaf checkPlane) 28672 112 = true := by decide +kernel
private theorem b28784 : rangeCheck (onLeaf checkPlane) 0 28784 = true := more (i:=28672) (j:=112) b28672 t28672 rfl
private theorem t28784 : rangeCheck (onLeaf checkPlane) 28784 112 = true := by decide +kernel
private theorem b28896 : rangeCheck (onLeaf checkPlane) 0 28896 = true := more (i:=28784) (j:=112) b28784 t28784 rfl
private theorem t28896 : rangeCheck (onLeaf checkPlane) 28896 112 = true := by decide +kernel
private theorem b29008 : rangeCheck (onLeaf checkPlane) 0 29008 = true := more (i:=28896) (j:=112) b28896 t28896 rfl
private theorem t29008 : rangeCheck (onLeaf checkPlane) 29008 112 = true := by decide +kernel
private theorem b29120 : rangeCheck (onLeaf checkPlane) 0 29120 = true := more (i:=29008) (j:=112) b29008 t29008 rfl
private theorem t29120 : rangeCheck (onLeaf checkPlane) 29120 112 = true := by decide +kernel
private theorem b29232 : rangeCheck (onLeaf checkPlane) 0 29232 = true := more (i:=29120) (j:=112) b29120 t29120 rfl
private theorem t29232 : rangeCheck (onLeaf checkPlane) 29232 112 = true := by decide +kernel
private theorem b29344 : rangeCheck (onLeaf checkPlane) 0 29344 = true := more (i:=29232) (j:=112) b29232 t29232 rfl
private theorem t29344 : rangeCheck (onLeaf checkPlane) 29344 112 = true := by decide +kernel
private theorem b29456 : rangeCheck (onLeaf checkPlane) 0 29456 = true := more (i:=29344) (j:=112) b29344 t29344 rfl
private theorem t29456 : rangeCheck (onLeaf checkPlane) 29456 112 = true := by decide +kernel
private theorem b29568 : rangeCheck (onLeaf checkPlane) 0 29568 = true := more (i:=29456) (j:=112) b29456 t29456 rfl
private theorem t29568 : rangeCheck (onLeaf checkPlane) 29568 112 = true := by decide +kernel
private theorem b29680 : rangeCheck (onLeaf checkPlane) 0 29680 = true := more (i:=29568) (j:=112) b29568 t29568 rfl
private theorem t29680 : rangeCheck (onLeaf checkPlane) 29680 112 = true := by decide +kernel
private theorem b29792 : rangeCheck (onLeaf checkPlane) 0 29792 = true := more (i:=29680) (j:=112) b29680 t29680 rfl
private theorem t29792 : rangeCheck (onLeaf checkPlane) 29792 112 = true := by decide +kernel
private theorem b29904 : rangeCheck (onLeaf checkPlane) 0 29904 = true := more (i:=29792) (j:=112) b29792 t29792 rfl
private theorem t29904 : rangeCheck (onLeaf checkPlane) 29904 112 = true := by decide +kernel
private theorem b30016 : rangeCheck (onLeaf checkPlane) 0 30016 = true := more (i:=29904) (j:=112) b29904 t29904 rfl
private theorem t30016 : rangeCheck (onLeaf checkPlane) 30016 112 = true := by decide +kernel
private theorem b30128 : rangeCheck (onLeaf checkPlane) 0 30128 = true := more (i:=30016) (j:=112) b30016 t30016 rfl
private theorem t30128 : rangeCheck (onLeaf checkPlane) 30128 112 = true := by decide +kernel
private theorem b30240 : rangeCheck (onLeaf checkPlane) 0 30240 = true := more (i:=30128) (j:=112) b30128 t30128 rfl
private theorem t30240 : rangeCheck (onLeaf checkPlane) 30240 112 = true := by decide +kernel
private theorem b30352 : rangeCheck (onLeaf checkPlane) 0 30352 = true := more (i:=30240) (j:=112) b30240 t30240 rfl
private theorem t30352 : rangeCheck (onLeaf checkPlane) 30352 112 = true := by decide +kernel
private theorem b30464 : rangeCheck (onLeaf checkPlane) 0 30464 = true := more (i:=30352) (j:=112) b30352 t30352 rfl
private theorem t30464 : rangeCheck (onLeaf checkPlane) 30464 112 = true := by decide +kernel
private theorem b30576 : rangeCheck (onLeaf checkPlane) 0 30576 = true := more (i:=30464) (j:=112) b30464 t30464 rfl
private theorem t30576 : rangeCheck (onLeaf checkPlane) 30576 112 = true := by decide +kernel
private theorem b30688 : rangeCheck (onLeaf checkPlane) 0 30688 = true := more (i:=30576) (j:=112) b30576 t30576 rfl
private theorem t30688 : rangeCheck (onLeaf checkPlane) 30688 112 = true := by decide +kernel
private theorem b30800 : rangeCheck (onLeaf checkPlane) 0 30800 = true := more (i:=30688) (j:=112) b30688 t30688 rfl
private theorem t30800 : rangeCheck (onLeaf checkPlane) 30800 112 = true := by decide +kernel
private theorem b30912 : rangeCheck (onLeaf checkPlane) 0 30912 = true := more (i:=30800) (j:=112) b30800 t30800 rfl
private theorem t30912 : rangeCheck (onLeaf checkPlane) 30912 112 = true := by decide +kernel
private theorem b31024 : rangeCheck (onLeaf checkPlane) 0 31024 = true := more (i:=30912) (j:=112) b30912 t30912 rfl
private theorem t31024 : rangeCheck (onLeaf checkPlane) 31024 112 = true := by decide +kernel
private theorem b31136 : rangeCheck (onLeaf checkPlane) 0 31136 = true := more (i:=31024) (j:=112) b31024 t31024 rfl
private theorem t31136 : rangeCheck (onLeaf checkPlane) 31136 112 = true := by decide +kernel
private theorem b31248 : rangeCheck (onLeaf checkPlane) 0 31248 = true := more (i:=31136) (j:=112) b31136 t31136 rfl
private theorem t31248 : rangeCheck (onLeaf checkPlane) 31248 112 = true := by decide +kernel
private theorem b31360 : rangeCheck (onLeaf checkPlane) 0 31360 = true := more (i:=31248) (j:=112) b31248 t31248 rfl
private theorem t31360 : rangeCheck (onLeaf checkPlane) 31360 112 = true := by decide +kernel
private theorem b31472 : rangeCheck (onLeaf checkPlane) 0 31472 = true := more (i:=31360) (j:=112) b31360 t31360 rfl
private theorem t31472 : rangeCheck (onLeaf checkPlane) 31472 112 = true := by decide +kernel
private theorem b31584 : rangeCheck (onLeaf checkPlane) 0 31584 = true := more (i:=31472) (j:=112) b31472 t31472 rfl
private theorem t31584 : rangeCheck (onLeaf checkPlane) 31584 112 = true := by decide +kernel
private theorem b31696 : rangeCheck (onLeaf checkPlane) 0 31696 = true := more (i:=31584) (j:=112) b31584 t31584 rfl
private theorem t31696 : rangeCheck (onLeaf checkPlane) 31696 112 = true := by decide +kernel
private theorem b31808 : rangeCheck (onLeaf checkPlane) 0 31808 = true := more (i:=31696) (j:=112) b31696 t31696 rfl
private theorem t31808 : rangeCheck (onLeaf checkPlane) 31808 112 = true := by decide +kernel
private theorem b31920 : rangeCheck (onLeaf checkPlane) 0 31920 = true := more (i:=31808) (j:=112) b31808 t31808 rfl
private theorem t31920 : rangeCheck (onLeaf checkPlane) 31920 112 = true := by decide +kernel
private theorem b32032 : rangeCheck (onLeaf checkPlane) 0 32032 = true := more (i:=31920) (j:=112) b31920 t31920 rfl
private theorem t32032 : rangeCheck (onLeaf checkPlane) 32032 112 = true := by decide +kernel
private theorem b32144 : rangeCheck (onLeaf checkPlane) 0 32144 = true := more (i:=32032) (j:=112) b32032 t32032 rfl
private theorem t32144 : rangeCheck (onLeaf checkPlane) 32144 112 = true := by decide +kernel
private theorem b32256 : rangeCheck (onLeaf checkPlane) 0 32256 = true := more (i:=32144) (j:=112) b32144 t32144 rfl
private theorem t32256 : rangeCheck (onLeaf checkPlane) 32256 112 = true := by decide +kernel
private theorem b32368 : rangeCheck (onLeaf checkPlane) 0 32368 = true := more (i:=32256) (j:=112) b32256 t32256 rfl
private theorem t32368 : rangeCheck (onLeaf checkPlane) 32368 112 = true := by decide +kernel
private theorem b32480 : rangeCheck (onLeaf checkPlane) 0 32480 = true := more (i:=32368) (j:=112) b32368 t32368 rfl
private theorem t32480 : rangeCheck (onLeaf checkPlane) 32480 112 = true := by decide +kernel
private theorem b32592 : rangeCheck (onLeaf checkPlane) 0 32592 = true := more (i:=32480) (j:=112) b32480 t32480 rfl
private theorem t32592 : rangeCheck (onLeaf checkPlane) 32592 112 = true := by decide +kernel
private theorem b32704 : rangeCheck (onLeaf checkPlane) 0 32704 = true := more (i:=32592) (j:=112) b32592 t32592 rfl
private theorem t32704 : rangeCheck (onLeaf checkPlane) 32704 112 = true := by decide +kernel
private theorem b32816 : rangeCheck (onLeaf checkPlane) 0 32816 = true := more (i:=32704) (j:=112) b32704 t32704 rfl
private theorem t32816 : rangeCheck (onLeaf checkPlane) 32816 112 = true := by decide +kernel
private theorem b32928 : rangeCheck (onLeaf checkPlane) 0 32928 = true := more (i:=32816) (j:=112) b32816 t32816 rfl
private theorem t32928 : rangeCheck (onLeaf checkPlane) 32928 112 = true := by decide +kernel
private theorem b33040 : rangeCheck (onLeaf checkPlane) 0 33040 = true := more (i:=32928) (j:=112) b32928 t32928 rfl
private theorem t33040 : rangeCheck (onLeaf checkPlane) 33040 112 = true := by decide +kernel
private theorem b33152 : rangeCheck (onLeaf checkPlane) 0 33152 = true := more (i:=33040) (j:=112) b33040 t33040 rfl
private theorem t33152 : rangeCheck (onLeaf checkPlane) 33152 112 = true := by decide +kernel
private theorem b33264 : rangeCheck (onLeaf checkPlane) 0 33264 = true := more (i:=33152) (j:=112) b33152 t33152 rfl
private theorem t33264 : rangeCheck (onLeaf checkPlane) 33264 112 = true := by decide +kernel
private theorem b33376 : rangeCheck (onLeaf checkPlane) 0 33376 = true := more (i:=33264) (j:=112) b33264 t33264 rfl
private theorem t33376 : rangeCheck (onLeaf checkPlane) 33376 112 = true := by decide +kernel
private theorem b33488 : rangeCheck (onLeaf checkPlane) 0 33488 = true := more (i:=33376) (j:=112) b33376 t33376 rfl
private theorem t33488 : rangeCheck (onLeaf checkPlane) 33488 112 = true := by decide +kernel
private theorem b33600 : rangeCheck (onLeaf checkPlane) 0 33600 = true := more (i:=33488) (j:=112) b33488 t33488 rfl
private theorem t33600 : rangeCheck (onLeaf checkPlane) 33600 112 = true := by decide +kernel
private theorem b33712 : rangeCheck (onLeaf checkPlane) 0 33712 = true := more (i:=33600) (j:=112) b33600 t33600 rfl
private theorem t33712 : rangeCheck (onLeaf checkPlane) 33712 112 = true := by decide +kernel
private theorem b33824 : rangeCheck (onLeaf checkPlane) 0 33824 = true := more (i:=33712) (j:=112) b33712 t33712 rfl
private theorem t33824 : rangeCheck (onLeaf checkPlane) 33824 112 = true := by decide +kernel
private theorem b33936 : rangeCheck (onLeaf checkPlane) 0 33936 = true := more (i:=33824) (j:=112) b33824 t33824 rfl
private theorem t33936 : rangeCheck (onLeaf checkPlane) 33936 112 = true := by decide +kernel
private theorem b34048 : rangeCheck (onLeaf checkPlane) 0 34048 = true := more (i:=33936) (j:=112) b33936 t33936 rfl
private theorem t34048 : rangeCheck (onLeaf checkPlane) 34048 112 = true := by decide +kernel
private theorem b34160 : rangeCheck (onLeaf checkPlane) 0 34160 = true := more (i:=34048) (j:=112) b34048 t34048 rfl
private theorem t34160 : rangeCheck (onLeaf checkPlane) 34160 112 = true := by decide +kernel
private theorem b34272 : rangeCheck (onLeaf checkPlane) 0 34272 = true := more (i:=34160) (j:=112) b34160 t34160 rfl
private theorem t34272 : rangeCheck (onLeaf checkPlane) 34272 112 = true := by decide +kernel
private theorem b34384 : rangeCheck (onLeaf checkPlane) 0 34384 = true := more (i:=34272) (j:=112) b34272 t34272 rfl
private theorem t34384 : rangeCheck (onLeaf checkPlane) 34384 112 = true := by decide +kernel
private theorem b34496 : rangeCheck (onLeaf checkPlane) 0 34496 = true := more (i:=34384) (j:=112) b34384 t34384 rfl
private theorem t34496 : rangeCheck (onLeaf checkPlane) 34496 112 = true := by decide +kernel
private theorem b34608 : rangeCheck (onLeaf checkPlane) 0 34608 = true := more (i:=34496) (j:=112) b34496 t34496 rfl
private theorem t34608 : rangeCheck (onLeaf checkPlane) 34608 112 = true := by decide +kernel
private theorem b34720 : rangeCheck (onLeaf checkPlane) 0 34720 = true := more (i:=34608) (j:=112) b34608 t34608 rfl
private theorem t34720 : rangeCheck (onLeaf checkPlane) 34720 112 = true := by decide +kernel
private theorem b34832 : rangeCheck (onLeaf checkPlane) 0 34832 = true := more (i:=34720) (j:=112) b34720 t34720 rfl
private theorem t34832 : rangeCheck (onLeaf checkPlane) 34832 112 = true := by decide +kernel
private theorem b34944 : rangeCheck (onLeaf checkPlane) 0 34944 = true := more (i:=34832) (j:=112) b34832 t34832 rfl
private theorem t34944 : rangeCheck (onLeaf checkPlane) 34944 112 = true := by decide +kernel
private theorem b35056 : rangeCheck (onLeaf checkPlane) 0 35056 = true := more (i:=34944) (j:=112) b34944 t34944 rfl
private theorem t35056 : rangeCheck (onLeaf checkPlane) 35056 112 = true := by decide +kernel
private theorem b35168 : rangeCheck (onLeaf checkPlane) 0 35168 = true := more (i:=35056) (j:=112) b35056 t35056 rfl
private theorem t35168 : rangeCheck (onLeaf checkPlane) 35168 112 = true := by decide +kernel
private theorem b35280 : rangeCheck (onLeaf checkPlane) 0 35280 = true := more (i:=35168) (j:=112) b35168 t35168 rfl
private theorem t35280 : rangeCheck (onLeaf checkPlane) 35280 112 = true := by decide +kernel
private theorem b35392 : rangeCheck (onLeaf checkPlane) 0 35392 = true := more (i:=35280) (j:=112) b35280 t35280 rfl
private theorem t35392 : rangeCheck (onLeaf checkPlane) 35392 112 = true := by decide +kernel
private theorem b35504 : rangeCheck (onLeaf checkPlane) 0 35504 = true := more (i:=35392) (j:=112) b35392 t35392 rfl
private theorem t35504 : rangeCheck (onLeaf checkPlane) 35504 112 = true := by decide +kernel
private theorem b35616 : rangeCheck (onLeaf checkPlane) 0 35616 = true := more (i:=35504) (j:=112) b35504 t35504 rfl
private theorem t35616 : rangeCheck (onLeaf checkPlane) 35616 112 = true := by decide +kernel
private theorem b35728 : rangeCheck (onLeaf checkPlane) 0 35728 = true := more (i:=35616) (j:=112) b35616 t35616 rfl
private theorem t35728 : rangeCheck (onLeaf checkPlane) 35728 112 = true := by decide +kernel
private theorem b35840 : rangeCheck (onLeaf checkPlane) 0 35840 = true := more (i:=35728) (j:=112) b35728 t35728 rfl
private theorem t35840 : rangeCheck (onLeaf checkPlane) 35840 112 = true := by decide +kernel
private theorem b35952 : rangeCheck (onLeaf checkPlane) 0 35952 = true := more (i:=35840) (j:=112) b35840 t35840 rfl
private theorem t35952 : rangeCheck (onLeaf checkPlane) 35952 112 = true := by decide +kernel
private theorem b36064 : rangeCheck (onLeaf checkPlane) 0 36064 = true := more (i:=35952) (j:=112) b35952 t35952 rfl
private theorem t36064 : rangeCheck (onLeaf checkPlane) 36064 112 = true := by decide +kernel
private theorem b36176 : rangeCheck (onLeaf checkPlane) 0 36176 = true := more (i:=36064) (j:=112) b36064 t36064 rfl
private theorem t36176 : rangeCheck (onLeaf checkPlane) 36176 112 = true := by decide +kernel
private theorem b36288 : rangeCheck (onLeaf checkPlane) 0 36288 = true := more (i:=36176) (j:=112) b36176 t36176 rfl
private theorem t36288 : rangeCheck (onLeaf checkPlane) 36288 112 = true := by decide +kernel
private theorem b36400 : rangeCheck (onLeaf checkPlane) 0 36400 = true := more (i:=36288) (j:=112) b36288 t36288 rfl
private theorem t36400 : rangeCheck (onLeaf checkPlane) 36400 112 = true := by decide +kernel
private theorem b36512 : rangeCheck (onLeaf checkPlane) 0 36512 = true := more (i:=36400) (j:=112) b36400 t36400 rfl
private theorem t36512 : rangeCheck (onLeaf checkPlane) 36512 112 = true := by decide +kernel
private theorem b36624 : rangeCheck (onLeaf checkPlane) 0 36624 = true := more (i:=36512) (j:=112) b36512 t36512 rfl
private theorem t36624 : rangeCheck (onLeaf checkPlane) 36624 112 = true := by decide +kernel
private theorem b36736 : rangeCheck (onLeaf checkPlane) 0 36736 = true := more (i:=36624) (j:=112) b36624 t36624 rfl
private theorem t36736 : rangeCheck (onLeaf checkPlane) 36736 112 = true := by decide +kernel
private theorem b36848 : rangeCheck (onLeaf checkPlane) 0 36848 = true := more (i:=36736) (j:=112) b36736 t36736 rfl
private theorem t36848 : rangeCheck (onLeaf checkPlane) 36848 112 = true := by decide +kernel
private theorem b36960 : rangeCheck (onLeaf checkPlane) 0 36960 = true := more (i:=36848) (j:=112) b36848 t36848 rfl
private theorem t36960 : rangeCheck (onLeaf checkPlane) 36960 112 = true := by decide +kernel
private theorem b37072 : rangeCheck (onLeaf checkPlane) 0 37072 = true := more (i:=36960) (j:=112) b36960 t36960 rfl
private theorem t37072 : rangeCheck (onLeaf checkPlane) 37072 112 = true := by decide +kernel
private theorem b37184 : rangeCheck (onLeaf checkPlane) 0 37184 = true := more (i:=37072) (j:=112) b37072 t37072 rfl
private theorem t37184 : rangeCheck (onLeaf checkPlane) 37184 112 = true := by decide +kernel
private theorem b37296 : rangeCheck (onLeaf checkPlane) 0 37296 = true := more (i:=37184) (j:=112) b37184 t37184 rfl
private theorem t37296 : rangeCheck (onLeaf checkPlane) 37296 112 = true := by decide +kernel
private theorem b37408 : rangeCheck (onLeaf checkPlane) 0 37408 = true := more (i:=37296) (j:=112) b37296 t37296 rfl
private theorem t37408 : rangeCheck (onLeaf checkPlane) 37408 112 = true := by decide +kernel
private theorem b37520 : rangeCheck (onLeaf checkPlane) 0 37520 = true := more (i:=37408) (j:=112) b37408 t37408 rfl
private theorem t37520 : rangeCheck (onLeaf checkPlane) 37520 112 = true := by decide +kernel
private theorem b37632 : rangeCheck (onLeaf checkPlane) 0 37632 = true := more (i:=37520) (j:=112) b37520 t37520 rfl
private theorem t37632 : rangeCheck (onLeaf checkPlane) 37632 112 = true := by decide +kernel
private theorem b37744 : rangeCheck (onLeaf checkPlane) 0 37744 = true := more (i:=37632) (j:=112) b37632 t37632 rfl
private theorem t37744 : rangeCheck (onLeaf checkPlane) 37744 112 = true := by decide +kernel
private theorem b37856 : rangeCheck (onLeaf checkPlane) 0 37856 = true := more (i:=37744) (j:=112) b37744 t37744 rfl
private theorem t37856 : rangeCheck (onLeaf checkPlane) 37856 112 = true := by decide +kernel
private theorem b37968 : rangeCheck (onLeaf checkPlane) 0 37968 = true := more (i:=37856) (j:=112) b37856 t37856 rfl
private theorem t37968 : rangeCheck (onLeaf checkPlane) 37968 112 = true := by decide +kernel
private theorem b38080 : rangeCheck (onLeaf checkPlane) 0 38080 = true := more (i:=37968) (j:=112) b37968 t37968 rfl
private theorem t38080 : rangeCheck (onLeaf checkPlane) 38080 112 = true := by decide +kernel
private theorem b38192 : rangeCheck (onLeaf checkPlane) 0 38192 = true := more (i:=38080) (j:=112) b38080 t38080 rfl
private theorem t38192 : rangeCheck (onLeaf checkPlane) 38192 112 = true := by decide +kernel
private theorem b38304 : rangeCheck (onLeaf checkPlane) 0 38304 = true := more (i:=38192) (j:=112) b38192 t38192 rfl
private theorem t38304 : rangeCheck (onLeaf checkPlane) 38304 112 = true := by decide +kernel
private theorem b38416 : rangeCheck (onLeaf checkPlane) 0 38416 = true := more (i:=38304) (j:=112) b38304 t38304 rfl
private theorem t38416 : rangeCheck (onLeaf checkPlane) 38416 112 = true := by decide +kernel
private theorem b38528 : rangeCheck (onLeaf checkPlane) 0 38528 = true := more (i:=38416) (j:=112) b38416 t38416 rfl
private theorem t38528 : rangeCheck (onLeaf checkPlane) 38528 112 = true := by decide +kernel
private theorem b38640 : rangeCheck (onLeaf checkPlane) 0 38640 = true := more (i:=38528) (j:=112) b38528 t38528 rfl
private theorem t38640 : rangeCheck (onLeaf checkPlane) 38640 112 = true := by decide +kernel
private theorem b38752 : rangeCheck (onLeaf checkPlane) 0 38752 = true := more (i:=38640) (j:=112) b38640 t38640 rfl
private theorem t38752 : rangeCheck (onLeaf checkPlane) 38752 112 = true := by decide +kernel
private theorem b38864 : rangeCheck (onLeaf checkPlane) 0 38864 = true := more (i:=38752) (j:=112) b38752 t38752 rfl
private theorem t38864 : rangeCheck (onLeaf checkPlane) 38864 112 = true := by decide +kernel
private theorem b38976 : rangeCheck (onLeaf checkPlane) 0 38976 = true := more (i:=38864) (j:=112) b38864 t38864 rfl
private theorem t38976 : rangeCheck (onLeaf checkPlane) 38976 112 = true := by decide +kernel
private theorem b39088 : rangeCheck (onLeaf checkPlane) 0 39088 = true := more (i:=38976) (j:=112) b38976 t38976 rfl
private theorem t39088 : rangeCheck (onLeaf checkPlane) 39088 112 = true := by decide +kernel
private theorem b39200 : rangeCheck (onLeaf checkPlane) 0 39200 = true := more (i:=39088) (j:=112) b39088 t39088 rfl
private theorem t39200 : rangeCheck (onLeaf checkPlane) 39200 112 = true := by decide +kernel
private theorem b39312 : rangeCheck (onLeaf checkPlane) 0 39312 = true := more (i:=39200) (j:=112) b39200 t39200 rfl
private theorem t39312 : rangeCheck (onLeaf checkPlane) 39312 112 = true := by decide +kernel
private theorem b39424 : rangeCheck (onLeaf checkPlane) 0 39424 = true := more (i:=39312) (j:=112) b39312 t39312 rfl
private theorem t39424 : rangeCheck (onLeaf checkPlane) 39424 112 = true := by decide +kernel
private theorem b39536 : rangeCheck (onLeaf checkPlane) 0 39536 = true := more (i:=39424) (j:=112) b39424 t39424 rfl
private theorem t39536 : rangeCheck (onLeaf checkPlane) 39536 112 = true := by decide +kernel
private theorem b39648 : rangeCheck (onLeaf checkPlane) 0 39648 = true := more (i:=39536) (j:=112) b39536 t39536 rfl
private theorem t39648 : rangeCheck (onLeaf checkPlane) 39648 112 = true := by decide +kernel
private theorem b39760 : rangeCheck (onLeaf checkPlane) 0 39760 = true := more (i:=39648) (j:=112) b39648 t39648 rfl
private theorem t39760 : rangeCheck (onLeaf checkPlane) 39760 112 = true := by decide +kernel
private theorem b39872 : rangeCheck (onLeaf checkPlane) 0 39872 = true := more (i:=39760) (j:=112) b39760 t39760 rfl
private theorem t39872 : rangeCheck (onLeaf checkPlane) 39872 112 = true := by decide +kernel
private theorem b39984 : rangeCheck (onLeaf checkPlane) 0 39984 = true := more (i:=39872) (j:=112) b39872 t39872 rfl
private theorem t39984 : rangeCheck (onLeaf checkPlane) 39984 112 = true := by decide +kernel
private theorem b40096 : rangeCheck (onLeaf checkPlane) 0 40096 = true := more (i:=39984) (j:=112) b39984 t39984 rfl
private theorem t40096 : rangeCheck (onLeaf checkPlane) 40096 112 = true := by decide +kernel
private theorem b40208 : rangeCheck (onLeaf checkPlane) 0 40208 = true := more (i:=40096) (j:=112) b40096 t40096 rfl
private theorem t40208 : rangeCheck (onLeaf checkPlane) 40208 112 = true := by decide +kernel
private theorem b40320 : rangeCheck (onLeaf checkPlane) 0 40320 = true := more (i:=40208) (j:=112) b40208 t40208 rfl
private theorem t40320 : rangeCheck (onLeaf checkPlane) 40320 112 = true := by decide +kernel
private theorem b40432 : rangeCheck (onLeaf checkPlane) 0 40432 = true := more (i:=40320) (j:=112) b40320 t40320 rfl
private theorem t40432 : rangeCheck (onLeaf checkPlane) 40432 112 = true := by decide +kernel
private theorem b40544 : rangeCheck (onLeaf checkPlane) 0 40544 = true := more (i:=40432) (j:=112) b40432 t40432 rfl
private theorem t40544 : rangeCheck (onLeaf checkPlane) 40544 112 = true := by decide +kernel
private theorem b40656 : rangeCheck (onLeaf checkPlane) 0 40656 = true := more (i:=40544) (j:=112) b40544 t40544 rfl
private theorem t40656 : rangeCheck (onLeaf checkPlane) 40656 112 = true := by decide +kernel
private theorem b40768 : rangeCheck (onLeaf checkPlane) 0 40768 = true := more (i:=40656) (j:=112) b40656 t40656 rfl
private theorem t40768 : rangeCheck (onLeaf checkPlane) 40768 112 = true := by decide +kernel
private theorem b40880 : rangeCheck (onLeaf checkPlane) 0 40880 = true := more (i:=40768) (j:=112) b40768 t40768 rfl
private theorem t40880 : rangeCheck (onLeaf checkPlane) 40880 112 = true := by decide +kernel
private theorem b40992 : rangeCheck (onLeaf checkPlane) 0 40992 = true := more (i:=40880) (j:=112) b40880 t40880 rfl
private theorem t40992 : rangeCheck (onLeaf checkPlane) 40992 112 = true := by decide +kernel
private theorem b41104 : rangeCheck (onLeaf checkPlane) 0 41104 = true := more (i:=40992) (j:=112) b40992 t40992 rfl
private theorem t41104 : rangeCheck (onLeaf checkPlane) 41104 112 = true := by decide +kernel
private theorem b41216 : rangeCheck (onLeaf checkPlane) 0 41216 = true := more (i:=41104) (j:=112) b41104 t41104 rfl
private theorem t41216 : rangeCheck (onLeaf checkPlane) 41216 112 = true := by decide +kernel
private theorem b41328 : rangeCheck (onLeaf checkPlane) 0 41328 = true := more (i:=41216) (j:=112) b41216 t41216 rfl
private theorem t41328 : rangeCheck (onLeaf checkPlane) 41328 112 = true := by decide +kernel
private theorem b41440 : rangeCheck (onLeaf checkPlane) 0 41440 = true := more (i:=41328) (j:=112) b41328 t41328 rfl
private theorem t41440 : rangeCheck (onLeaf checkPlane) 41440 112 = true := by decide +kernel
private theorem b41552 : rangeCheck (onLeaf checkPlane) 0 41552 = true := more (i:=41440) (j:=112) b41440 t41440 rfl
private theorem t41552 : rangeCheck (onLeaf checkPlane) 41552 112 = true := by decide +kernel
private theorem b41664 : rangeCheck (onLeaf checkPlane) 0 41664 = true := more (i:=41552) (j:=112) b41552 t41552 rfl
private theorem t41664 : rangeCheck (onLeaf checkPlane) 41664 112 = true := by decide +kernel
private theorem b41776 : rangeCheck (onLeaf checkPlane) 0 41776 = true := more (i:=41664) (j:=112) b41664 t41664 rfl
private theorem t41776 : rangeCheck (onLeaf checkPlane) 41776 112 = true := by decide +kernel
private theorem b41888 : rangeCheck (onLeaf checkPlane) 0 41888 = true := more (i:=41776) (j:=112) b41776 t41776 rfl
private theorem t41888 : rangeCheck (onLeaf checkPlane) 41888 112 = true := by decide +kernel
private theorem b42000 : rangeCheck (onLeaf checkPlane) 0 42000 = true := more (i:=41888) (j:=112) b41888 t41888 rfl
private theorem t42000 : rangeCheck (onLeaf checkPlane) 42000 112 = true := by decide +kernel
private theorem b42112 : rangeCheck (onLeaf checkPlane) 0 42112 = true := more (i:=42000) (j:=112) b42000 t42000 rfl
private theorem t42112 : rangeCheck (onLeaf checkPlane) 42112 112 = true := by decide +kernel
private theorem b42224 : rangeCheck (onLeaf checkPlane) 0 42224 = true := more (i:=42112) (j:=112) b42112 t42112 rfl
private theorem t42224 : rangeCheck (onLeaf checkPlane) 42224 112 = true := by decide +kernel
private theorem b42336 : rangeCheck (onLeaf checkPlane) 0 42336 = true := more (i:=42224) (j:=112) b42224 t42224 rfl
private theorem t42336 : rangeCheck (onLeaf checkPlane) 42336 112 = true := by decide +kernel
private theorem b42448 : rangeCheck (onLeaf checkPlane) 0 42448 = true := more (i:=42336) (j:=112) b42336 t42336 rfl
private theorem t42448 : rangeCheck (onLeaf checkPlane) 42448 112 = true := by decide +kernel
private theorem b42560 : rangeCheck (onLeaf checkPlane) 0 42560 = true := more (i:=42448) (j:=112) b42448 t42448 rfl
private theorem t42560 : rangeCheck (onLeaf checkPlane) 42560 112 = true := by decide +kernel
private theorem b42672 : rangeCheck (onLeaf checkPlane) 0 42672 = true := more (i:=42560) (j:=112) b42560 t42560 rfl
private theorem t42672 : rangeCheck (onLeaf checkPlane) 42672 112 = true := by decide +kernel
private theorem b42784 : rangeCheck (onLeaf checkPlane) 0 42784 = true := more (i:=42672) (j:=112) b42672 t42672 rfl
private theorem t42784 : rangeCheck (onLeaf checkPlane) 42784 112 = true := by decide +kernel
private theorem b42896 : rangeCheck (onLeaf checkPlane) 0 42896 = true := more (i:=42784) (j:=112) b42784 t42784 rfl
private theorem t42896 : rangeCheck (onLeaf checkPlane) 42896 112 = true := by decide +kernel
private theorem b43008 : rangeCheck (onLeaf checkPlane) 0 43008 = true := more (i:=42896) (j:=112) b42896 t42896 rfl
private theorem t43008 : rangeCheck (onLeaf checkPlane) 43008 112 = true := by decide +kernel
private theorem b43120 : rangeCheck (onLeaf checkPlane) 0 43120 = true := more (i:=43008) (j:=112) b43008 t43008 rfl
private theorem t43120 : rangeCheck (onLeaf checkPlane) 43120 112 = true := by decide +kernel
private theorem b43232 : rangeCheck (onLeaf checkPlane) 0 43232 = true := more (i:=43120) (j:=112) b43120 t43120 rfl
private theorem t43232 : rangeCheck (onLeaf checkPlane) 43232 112 = true := by decide +kernel
private theorem b43344 : rangeCheck (onLeaf checkPlane) 0 43344 = true := more (i:=43232) (j:=112) b43232 t43232 rfl
private theorem t43344 : rangeCheck (onLeaf checkPlane) 43344 112 = true := by decide +kernel
private theorem b43456 : rangeCheck (onLeaf checkPlane) 0 43456 = true := more (i:=43344) (j:=112) b43344 t43344 rfl
private theorem t43456 : rangeCheck (onLeaf checkPlane) 43456 112 = true := by decide +kernel
private theorem b43568 : rangeCheck (onLeaf checkPlane) 0 43568 = true := more (i:=43456) (j:=112) b43456 t43456 rfl
private theorem t43568 : rangeCheck (onLeaf checkPlane) 43568 112 = true := by decide +kernel
private theorem b43680 : rangeCheck (onLeaf checkPlane) 0 43680 = true := more (i:=43568) (j:=112) b43568 t43568 rfl
private theorem t43680 : rangeCheck (onLeaf checkPlane) 43680 112 = true := by decide +kernel
private theorem b43792 : rangeCheck (onLeaf checkPlane) 0 43792 = true := more (i:=43680) (j:=112) b43680 t43680 rfl
private theorem t43792 : rangeCheck (onLeaf checkPlane) 43792 112 = true := by decide +kernel
private theorem b43904 : rangeCheck (onLeaf checkPlane) 0 43904 = true := more (i:=43792) (j:=112) b43792 t43792 rfl
private theorem t43904 : rangeCheck (onLeaf checkPlane) 43904 112 = true := by decide +kernel
private theorem b44016 : rangeCheck (onLeaf checkPlane) 0 44016 = true := more (i:=43904) (j:=112) b43904 t43904 rfl
private theorem t44016 : rangeCheck (onLeaf checkPlane) 44016 112 = true := by decide +kernel
private theorem b44128 : rangeCheck (onLeaf checkPlane) 0 44128 = true := more (i:=44016) (j:=112) b44016 t44016 rfl
private theorem t44128 : rangeCheck (onLeaf checkPlane) 44128 112 = true := by decide +kernel
private theorem b44240 : rangeCheck (onLeaf checkPlane) 0 44240 = true := more (i:=44128) (j:=112) b44128 t44128 rfl
private theorem t44240 : rangeCheck (onLeaf checkPlane) 44240 112 = true := by decide +kernel
private theorem b44352 : rangeCheck (onLeaf checkPlane) 0 44352 = true := more (i:=44240) (j:=112) b44240 t44240 rfl
private theorem t44352 : rangeCheck (onLeaf checkPlane) 44352 112 = true := by decide +kernel
private theorem b44464 : rangeCheck (onLeaf checkPlane) 0 44464 = true := more (i:=44352) (j:=112) b44352 t44352 rfl
private theorem t44464 : rangeCheck (onLeaf checkPlane) 44464 112 = true := by decide +kernel
private theorem b44576 : rangeCheck (onLeaf checkPlane) 0 44576 = true := more (i:=44464) (j:=112) b44464 t44464 rfl
private theorem t44576 : rangeCheck (onLeaf checkPlane) 44576 112 = true := by decide +kernel
private theorem b44688 : rangeCheck (onLeaf checkPlane) 0 44688 = true := more (i:=44576) (j:=112) b44576 t44576 rfl
private theorem t44688 : rangeCheck (onLeaf checkPlane) 44688 112 = true := by decide +kernel
private theorem b44800 : rangeCheck (onLeaf checkPlane) 0 44800 = true := more (i:=44688) (j:=112) b44688 t44688 rfl
private theorem t44800 : rangeCheck (onLeaf checkPlane) 44800 112 = true := by decide +kernel
private theorem b44912 : rangeCheck (onLeaf checkPlane) 0 44912 = true := more (i:=44800) (j:=112) b44800 t44800 rfl
private theorem t44912 : rangeCheck (onLeaf checkPlane) 44912 112 = true := by decide +kernel
private theorem b45024 : rangeCheck (onLeaf checkPlane) 0 45024 = true := more (i:=44912) (j:=112) b44912 t44912 rfl
private theorem t45024 : rangeCheck (onLeaf checkPlane) 45024 112 = true := by decide +kernel
private theorem b45136 : rangeCheck (onLeaf checkPlane) 0 45136 = true := more (i:=45024) (j:=112) b45024 t45024 rfl
private theorem t45136 : rangeCheck (onLeaf checkPlane) 45136 112 = true := by decide +kernel
private theorem b45248 : rangeCheck (onLeaf checkPlane) 0 45248 = true := more (i:=45136) (j:=112) b45136 t45136 rfl
private theorem t45248 : rangeCheck (onLeaf checkPlane) 45248 112 = true := by decide +kernel
private theorem b45360 : rangeCheck (onLeaf checkPlane) 0 45360 = true := more (i:=45248) (j:=112) b45248 t45248 rfl
private theorem t45360 : rangeCheck (onLeaf checkPlane) 45360 112 = true := by decide +kernel
private theorem b45472 : rangeCheck (onLeaf checkPlane) 0 45472 = true := more (i:=45360) (j:=112) b45360 t45360 rfl
private theorem t45472 : rangeCheck (onLeaf checkPlane) 45472 112 = true := by decide +kernel
private theorem b45584 : rangeCheck (onLeaf checkPlane) 0 45584 = true := more (i:=45472) (j:=112) b45472 t45472 rfl
private theorem t45584 : rangeCheck (onLeaf checkPlane) 45584 112 = true := by decide +kernel
private theorem b45696 : rangeCheck (onLeaf checkPlane) 0 45696 = true := more (i:=45584) (j:=112) b45584 t45584 rfl
private theorem t45696 : rangeCheck (onLeaf checkPlane) 45696 112 = true := by decide +kernel
private theorem b45808 : rangeCheck (onLeaf checkPlane) 0 45808 = true := more (i:=45696) (j:=112) b45696 t45696 rfl
private theorem t45808 : rangeCheck (onLeaf checkPlane) 45808 112 = true := by decide +kernel
private theorem b45920 : rangeCheck (onLeaf checkPlane) 0 45920 = true := more (i:=45808) (j:=112) b45808 t45808 rfl
private theorem t45920 : rangeCheck (onLeaf checkPlane) 45920 112 = true := by decide +kernel
private theorem b46032 : rangeCheck (onLeaf checkPlane) 0 46032 = true := more (i:=45920) (j:=112) b45920 t45920 rfl
private theorem t46032 : rangeCheck (onLeaf checkPlane) 46032 112 = true := by decide +kernel
private theorem b46144 : rangeCheck (onLeaf checkPlane) 0 46144 = true := more (i:=46032) (j:=112) b46032 t46032 rfl
private theorem t46144 : rangeCheck (onLeaf checkPlane) 46144 112 = true := by decide +kernel
private theorem b46256 : rangeCheck (onLeaf checkPlane) 0 46256 = true := more (i:=46144) (j:=112) b46144 t46144 rfl
private theorem t46256 : rangeCheck (onLeaf checkPlane) 46256 112 = true := by decide +kernel
private theorem b46368 : rangeCheck (onLeaf checkPlane) 0 46368 = true := more (i:=46256) (j:=112) b46256 t46256 rfl
private theorem t46368 : rangeCheck (onLeaf checkPlane) 46368 112 = true := by decide +kernel
private theorem b46480 : rangeCheck (onLeaf checkPlane) 0 46480 = true := more (i:=46368) (j:=112) b46368 t46368 rfl
private theorem t46480 : rangeCheck (onLeaf checkPlane) 46480 112 = true := by decide +kernel
private theorem b46592 : rangeCheck (onLeaf checkPlane) 0 46592 = true := more (i:=46480) (j:=112) b46480 t46480 rfl
private theorem t46592 : rangeCheck (onLeaf checkPlane) 46592 112 = true := by decide +kernel
private theorem b46704 : rangeCheck (onLeaf checkPlane) 0 46704 = true := more (i:=46592) (j:=112) b46592 t46592 rfl
private theorem t46704 : rangeCheck (onLeaf checkPlane) 46704 112 = true := by decide +kernel
private theorem b46816 : rangeCheck (onLeaf checkPlane) 0 46816 = true := more (i:=46704) (j:=112) b46704 t46704 rfl
private theorem t46816 : rangeCheck (onLeaf checkPlane) 46816 112 = true := by decide +kernel
private theorem b46928 : rangeCheck (onLeaf checkPlane) 0 46928 = true := more (i:=46816) (j:=112) b46816 t46816 rfl
private theorem t46928 : rangeCheck (onLeaf checkPlane) 46928 112 = true := by decide +kernel
private theorem b47040 : rangeCheck (onLeaf checkPlane) 0 47040 = true := more (i:=46928) (j:=112) b46928 t46928 rfl
private theorem t47040 : rangeCheck (onLeaf checkPlane) 47040 112 = true := by decide +kernel
private theorem b47152 : rangeCheck (onLeaf checkPlane) 0 47152 = true := more (i:=47040) (j:=112) b47040 t47040 rfl
private theorem t47152 : rangeCheck (onLeaf checkPlane) 47152 112 = true := by decide +kernel
private theorem b47264 : rangeCheck (onLeaf checkPlane) 0 47264 = true := more (i:=47152) (j:=112) b47152 t47152 rfl
private theorem t47264 : rangeCheck (onLeaf checkPlane) 47264 112 = true := by decide +kernel
private theorem b47376 : rangeCheck (onLeaf checkPlane) 0 47376 = true := more (i:=47264) (j:=112) b47264 t47264 rfl
private theorem t47376 : rangeCheck (onLeaf checkPlane) 47376 112 = true := by decide +kernel
private theorem b47488 : rangeCheck (onLeaf checkPlane) 0 47488 = true := more (i:=47376) (j:=112) b47376 t47376 rfl
private theorem t47488 : rangeCheck (onLeaf checkPlane) 47488 112 = true := by decide +kernel
private theorem b47600 : rangeCheck (onLeaf checkPlane) 0 47600 = true := more (i:=47488) (j:=112) b47488 t47488 rfl
private theorem t47600 : rangeCheck (onLeaf checkPlane) 47600 112 = true := by decide +kernel
private theorem b47712 : rangeCheck (onLeaf checkPlane) 0 47712 = true := more (i:=47600) (j:=112) b47600 t47600 rfl
private theorem t47712 : rangeCheck (onLeaf checkPlane) 47712 112 = true := by decide +kernel
private theorem b47824 : rangeCheck (onLeaf checkPlane) 0 47824 = true := more (i:=47712) (j:=112) b47712 t47712 rfl
private theorem t47824 : rangeCheck (onLeaf checkPlane) 47824 112 = true := by decide +kernel
private theorem b47936 : rangeCheck (onLeaf checkPlane) 0 47936 = true := more (i:=47824) (j:=112) b47824 t47824 rfl
private theorem t47936 : rangeCheck (onLeaf checkPlane) 47936 112 = true := by decide +kernel
private theorem b48048 : rangeCheck (onLeaf checkPlane) 0 48048 = true := more (i:=47936) (j:=112) b47936 t47936 rfl
private theorem t48048 : rangeCheck (onLeaf checkPlane) 48048 112 = true := by decide +kernel
private theorem b48160 : rangeCheck (onLeaf checkPlane) 0 48160 = true := more (i:=48048) (j:=112) b48048 t48048 rfl
private theorem t48160 : rangeCheck (onLeaf checkPlane) 48160 112 = true := by decide +kernel
private theorem b48272 : rangeCheck (onLeaf checkPlane) 0 48272 = true := more (i:=48160) (j:=112) b48160 t48160 rfl
private theorem t48272 : rangeCheck (onLeaf checkPlane) 48272 112 = true := by decide +kernel
private theorem b48384 : rangeCheck (onLeaf checkPlane) 0 48384 = true := more (i:=48272) (j:=112) b48272 t48272 rfl
private theorem t48384 : rangeCheck (onLeaf checkPlane) 48384 112 = true := by decide +kernel
private theorem b48496 : rangeCheck (onLeaf checkPlane) 0 48496 = true := more (i:=48384) (j:=112) b48384 t48384 rfl
private theorem t48496 : rangeCheck (onLeaf checkPlane) 48496 112 = true := by decide +kernel
private theorem b48608 : rangeCheck (onLeaf checkPlane) 0 48608 = true := more (i:=48496) (j:=112) b48496 t48496 rfl
private theorem t48608 : rangeCheck (onLeaf checkPlane) 48608 112 = true := by decide +kernel
private theorem b48720 : rangeCheck (onLeaf checkPlane) 0 48720 = true := more (i:=48608) (j:=112) b48608 t48608 rfl
private theorem t48720 : rangeCheck (onLeaf checkPlane) 48720 112 = true := by decide +kernel
private theorem b48832 : rangeCheck (onLeaf checkPlane) 0 48832 = true := more (i:=48720) (j:=112) b48720 t48720 rfl
private theorem t48832 : rangeCheck (onLeaf checkPlane) 48832 112 = true := by decide +kernel
private theorem b48944 : rangeCheck (onLeaf checkPlane) 0 48944 = true := more (i:=48832) (j:=112) b48832 t48832 rfl
private theorem t48944 : rangeCheck (onLeaf checkPlane) 48944 112 = true := by decide +kernel
private theorem b49056 : rangeCheck (onLeaf checkPlane) 0 49056 = true := more (i:=48944) (j:=112) b48944 t48944 rfl
private theorem t49056 : rangeCheck (onLeaf checkPlane) 49056 112 = true := by decide +kernel
private theorem b49168 : rangeCheck (onLeaf checkPlane) 0 49168 = true := more (i:=49056) (j:=112) b49056 t49056 rfl
private theorem t49168 : rangeCheck (onLeaf checkPlane) 49168 112 = true := by decide +kernel
private theorem b49280 : rangeCheck (onLeaf checkPlane) 0 49280 = true := more (i:=49168) (j:=112) b49168 t49168 rfl
private theorem t49280 : rangeCheck (onLeaf checkPlane) 49280 112 = true := by decide +kernel
private theorem b49392 : rangeCheck (onLeaf checkPlane) 0 49392 = true := more (i:=49280) (j:=112) b49280 t49280 rfl
private theorem t49392 : rangeCheck (onLeaf checkPlane) 49392 112 = true := by decide +kernel
private theorem b49504 : rangeCheck (onLeaf checkPlane) 0 49504 = true := more (i:=49392) (j:=112) b49392 t49392 rfl
private theorem t49504 : rangeCheck (onLeaf checkPlane) 49504 112 = true := by decide +kernel
private theorem b49616 : rangeCheck (onLeaf checkPlane) 0 49616 = true := more (i:=49504) (j:=112) b49504 t49504 rfl
private theorem t49616 : rangeCheck (onLeaf checkPlane) 49616 112 = true := by decide +kernel
private theorem b49728 : rangeCheck (onLeaf checkPlane) 0 49728 = true := more (i:=49616) (j:=112) b49616 t49616 rfl
private theorem t49728 : rangeCheck (onLeaf checkPlane) 49728 112 = true := by decide +kernel
private theorem b49840 : rangeCheck (onLeaf checkPlane) 0 49840 = true := more (i:=49728) (j:=112) b49728 t49728 rfl
private theorem t49840 : rangeCheck (onLeaf checkPlane) 49840 112 = true := by decide +kernel
private theorem b49952 : rangeCheck (onLeaf checkPlane) 0 49952 = true := more (i:=49840) (j:=112) b49840 t49840 rfl
private theorem t49952 : rangeCheck (onLeaf checkPlane) 49952 112 = true := by decide +kernel
private theorem b50064 : rangeCheck (onLeaf checkPlane) 0 50064 = true := more (i:=49952) (j:=112) b49952 t49952 rfl
private theorem t50064 : rangeCheck (onLeaf checkPlane) 50064 112 = true := by decide +kernel
private theorem b50176 : rangeCheck (onLeaf checkPlane) 0 50176 = true := more (i:=50064) (j:=112) b50064 t50064 rfl
private theorem t50176 : rangeCheck (onLeaf checkPlane) 50176 112 = true := by decide +kernel
private theorem b50288 : rangeCheck (onLeaf checkPlane) 0 50288 = true := more (i:=50176) (j:=112) b50176 t50176 rfl
private theorem t50288 : rangeCheck (onLeaf checkPlane) 50288 112 = true := by decide +kernel
private theorem b50400 : rangeCheck (onLeaf checkPlane) 0 50400 = true := more (i:=50288) (j:=112) b50288 t50288 rfl
private theorem t50400 : rangeCheck (onLeaf checkPlane) 50400 112 = true := by decide +kernel
private theorem b50512 : rangeCheck (onLeaf checkPlane) 0 50512 = true := more (i:=50400) (j:=112) b50400 t50400 rfl
private theorem t50512 : rangeCheck (onLeaf checkPlane) 50512 112 = true := by decide +kernel
private theorem b50624 : rangeCheck (onLeaf checkPlane) 0 50624 = true := more (i:=50512) (j:=112) b50512 t50512 rfl
private theorem t50624 : rangeCheck (onLeaf checkPlane) 50624 112 = true := by decide +kernel
private theorem b50736 : rangeCheck (onLeaf checkPlane) 0 50736 = true := more (i:=50624) (j:=112) b50624 t50624 rfl
private theorem t50736 : rangeCheck (onLeaf checkPlane) 50736 112 = true := by decide +kernel
private theorem b50848 : rangeCheck (onLeaf checkPlane) 0 50848 = true := more (i:=50736) (j:=112) b50736 t50736 rfl
private theorem t50848 : rangeCheck (onLeaf checkPlane) 50848 112 = true := by decide +kernel
private theorem b50960 : rangeCheck (onLeaf checkPlane) 0 50960 = true := more (i:=50848) (j:=112) b50848 t50848 rfl
private theorem t50960 : rangeCheck (onLeaf checkPlane) 50960 112 = true := by decide +kernel
private theorem b51072 : rangeCheck (onLeaf checkPlane) 0 51072 = true := more (i:=50960) (j:=112) b50960 t50960 rfl
private theorem t51072 : rangeCheck (onLeaf checkPlane) 51072 112 = true := by decide +kernel
private theorem b51184 : rangeCheck (onLeaf checkPlane) 0 51184 = true := more (i:=51072) (j:=112) b51072 t51072 rfl
private theorem t51184 : rangeCheck (onLeaf checkPlane) 51184 112 = true := by decide +kernel
private theorem b51296 : rangeCheck (onLeaf checkPlane) 0 51296 = true := more (i:=51184) (j:=112) b51184 t51184 rfl
private theorem t51296 : rangeCheck (onLeaf checkPlane) 51296 112 = true := by decide +kernel
private theorem b51408 : rangeCheck (onLeaf checkPlane) 0 51408 = true := more (i:=51296) (j:=112) b51296 t51296 rfl
private theorem t51408 : rangeCheck (onLeaf checkPlane) 51408 112 = true := by decide +kernel
private theorem b51520 : rangeCheck (onLeaf checkPlane) 0 51520 = true := more (i:=51408) (j:=112) b51408 t51408 rfl
private theorem t51520 : rangeCheck (onLeaf checkPlane) 51520 112 = true := by decide +kernel
private theorem b51632 : rangeCheck (onLeaf checkPlane) 0 51632 = true := more (i:=51520) (j:=112) b51520 t51520 rfl
private theorem t51632 : rangeCheck (onLeaf checkPlane) 51632 112 = true := by decide +kernel
private theorem b51744 : rangeCheck (onLeaf checkPlane) 0 51744 = true := more (i:=51632) (j:=112) b51632 t51632 rfl
private theorem t51744 : rangeCheck (onLeaf checkPlane) 51744 112 = true := by decide +kernel
private theorem b51856 : rangeCheck (onLeaf checkPlane) 0 51856 = true := more (i:=51744) (j:=112) b51744 t51744 rfl
private theorem t51856 : rangeCheck (onLeaf checkPlane) 51856 112 = true := by decide +kernel
private theorem b51968 : rangeCheck (onLeaf checkPlane) 0 51968 = true := more (i:=51856) (j:=112) b51856 t51856 rfl
private theorem t51968 : rangeCheck (onLeaf checkPlane) 51968 112 = true := by decide +kernel
private theorem b52080 : rangeCheck (onLeaf checkPlane) 0 52080 = true := more (i:=51968) (j:=112) b51968 t51968 rfl
private theorem t52080 : rangeCheck (onLeaf checkPlane) 52080 112 = true := by decide +kernel
private theorem b52192 : rangeCheck (onLeaf checkPlane) 0 52192 = true := more (i:=52080) (j:=112) b52080 t52080 rfl
private theorem t52192 : rangeCheck (onLeaf checkPlane) 52192 112 = true := by decide +kernel
private theorem b52304 : rangeCheck (onLeaf checkPlane) 0 52304 = true := more (i:=52192) (j:=112) b52192 t52192 rfl
private theorem t52304 : rangeCheck (onLeaf checkPlane) 52304 112 = true := by decide +kernel
private theorem b52416 : rangeCheck (onLeaf checkPlane) 0 52416 = true := more (i:=52304) (j:=112) b52304 t52304 rfl
private theorem t52416 : rangeCheck (onLeaf checkPlane) 52416 112 = true := by decide +kernel
private theorem b52528 : rangeCheck (onLeaf checkPlane) 0 52528 = true := more (i:=52416) (j:=112) b52416 t52416 rfl
private theorem t52528 : rangeCheck (onLeaf checkPlane) 52528 112 = true := by decide +kernel
private theorem b52640 : rangeCheck (onLeaf checkPlane) 0 52640 = true := more (i:=52528) (j:=112) b52528 t52528 rfl
private theorem t52640 : rangeCheck (onLeaf checkPlane) 52640 112 = true := by decide +kernel
private theorem b52752 : rangeCheck (onLeaf checkPlane) 0 52752 = true := more (i:=52640) (j:=112) b52640 t52640 rfl
private theorem t52752 : rangeCheck (onLeaf checkPlane) 52752 112 = true := by decide +kernel
private theorem b52864 : rangeCheck (onLeaf checkPlane) 0 52864 = true := more (i:=52752) (j:=112) b52752 t52752 rfl
private theorem t52864 : rangeCheck (onLeaf checkPlane) 52864 112 = true := by decide +kernel
private theorem b52976 : rangeCheck (onLeaf checkPlane) 0 52976 = true := more (i:=52864) (j:=112) b52864 t52864 rfl
private theorem t52976 : rangeCheck (onLeaf checkPlane) 52976 112 = true := by decide +kernel
private theorem b53088 : rangeCheck (onLeaf checkPlane) 0 53088 = true := more (i:=52976) (j:=112) b52976 t52976 rfl
private theorem t53088 : rangeCheck (onLeaf checkPlane) 53088 112 = true := by decide +kernel
private theorem b53200 : rangeCheck (onLeaf checkPlane) 0 53200 = true := more (i:=53088) (j:=112) b53088 t53088 rfl
private theorem t53200 : rangeCheck (onLeaf checkPlane) 53200 112 = true := by decide +kernel
private theorem b53312 : rangeCheck (onLeaf checkPlane) 0 53312 = true := more (i:=53200) (j:=112) b53200 t53200 rfl
private theorem t53312 : rangeCheck (onLeaf checkPlane) 53312 112 = true := by decide +kernel
private theorem b53424 : rangeCheck (onLeaf checkPlane) 0 53424 = true := more (i:=53312) (j:=112) b53312 t53312 rfl
private theorem t53424 : rangeCheck (onLeaf checkPlane) 53424 112 = true := by decide +kernel
private theorem b53536 : rangeCheck (onLeaf checkPlane) 0 53536 = true := more (i:=53424) (j:=112) b53424 t53424 rfl
private theorem t53536 : rangeCheck (onLeaf checkPlane) 53536 112 = true := by decide +kernel
private theorem b53648 : rangeCheck (onLeaf checkPlane) 0 53648 = true := more (i:=53536) (j:=112) b53536 t53536 rfl
private theorem t53648 : rangeCheck (onLeaf checkPlane) 53648 112 = true := by decide +kernel
private theorem b53760 : rangeCheck (onLeaf checkPlane) 0 53760 = true := more (i:=53648) (j:=112) b53648 t53648 rfl
private theorem t53760 : rangeCheck (onLeaf checkPlane) 53760 112 = true := by decide +kernel
private theorem b53872 : rangeCheck (onLeaf checkPlane) 0 53872 = true := more (i:=53760) (j:=112) b53760 t53760 rfl
private theorem t53872 : rangeCheck (onLeaf checkPlane) 53872 112 = true := by decide +kernel
private theorem b53984 : rangeCheck (onLeaf checkPlane) 0 53984 = true := more (i:=53872) (j:=112) b53872 t53872 rfl
private theorem t53984 : rangeCheck (onLeaf checkPlane) 53984 112 = true := by decide +kernel
private theorem b54096 : rangeCheck (onLeaf checkPlane) 0 54096 = true := more (i:=53984) (j:=112) b53984 t53984 rfl
private theorem t54096 : rangeCheck (onLeaf checkPlane) 54096 112 = true := by decide +kernel
private theorem b54208 : rangeCheck (onLeaf checkPlane) 0 54208 = true := more (i:=54096) (j:=112) b54096 t54096 rfl
private theorem t54208 : rangeCheck (onLeaf checkPlane) 54208 112 = true := by decide +kernel
private theorem b54320 : rangeCheck (onLeaf checkPlane) 0 54320 = true := more (i:=54208) (j:=112) b54208 t54208 rfl
private theorem t54320 : rangeCheck (onLeaf checkPlane) 54320 112 = true := by decide +kernel
private theorem b54432 : rangeCheck (onLeaf checkPlane) 0 54432 = true := more (i:=54320) (j:=112) b54320 t54320 rfl
private theorem t54432 : rangeCheck (onLeaf checkPlane) 54432 112 = true := by decide +kernel
private theorem b54544 : rangeCheck (onLeaf checkPlane) 0 54544 = true := more (i:=54432) (j:=112) b54432 t54432 rfl
private theorem t54544 : rangeCheck (onLeaf checkPlane) 54544 112 = true := by decide +kernel
private theorem b54656 : rangeCheck (onLeaf checkPlane) 0 54656 = true := more (i:=54544) (j:=112) b54544 t54544 rfl
private theorem t54656 : rangeCheck (onLeaf checkPlane) 54656 112 = true := by decide +kernel
private theorem b54768 : rangeCheck (onLeaf checkPlane) 0 54768 = true := more (i:=54656) (j:=112) b54656 t54656 rfl
private theorem t54768 : rangeCheck (onLeaf checkPlane) 54768 112 = true := by decide +kernel
private theorem b54880 : rangeCheck (onLeaf checkPlane) 0 54880 = true := more (i:=54768) (j:=112) b54768 t54768 rfl
private theorem t54880 : rangeCheck (onLeaf checkPlane) 54880 112 = true := by decide +kernel
private theorem b54992 : rangeCheck (onLeaf checkPlane) 0 54992 = true := more (i:=54880) (j:=112) b54880 t54880 rfl
private theorem t54992 : rangeCheck (onLeaf checkPlane) 54992 112 = true := by decide +kernel
private theorem b55104 : rangeCheck (onLeaf checkPlane) 0 55104 = true := more (i:=54992) (j:=112) b54992 t54992 rfl
private theorem t55104 : rangeCheck (onLeaf checkPlane) 55104 112 = true := by decide +kernel
private theorem b55216 : rangeCheck (onLeaf checkPlane) 0 55216 = true := more (i:=55104) (j:=112) b55104 t55104 rfl
private theorem t55216 : rangeCheck (onLeaf checkPlane) 55216 112 = true := by decide +kernel
private theorem b55328 : rangeCheck (onLeaf checkPlane) 0 55328 = true := more (i:=55216) (j:=112) b55216 t55216 rfl
private theorem t55328 : rangeCheck (onLeaf checkPlane) 55328 112 = true := by decide +kernel
private theorem b55440 : rangeCheck (onLeaf checkPlane) 0 55440 = true := more (i:=55328) (j:=112) b55328 t55328 rfl
private theorem t55440 : rangeCheck (onLeaf checkPlane) 55440 112 = true := by decide +kernel
private theorem b55552 : rangeCheck (onLeaf checkPlane) 0 55552 = true := more (i:=55440) (j:=112) b55440 t55440 rfl
private theorem t55552 : rangeCheck (onLeaf checkPlane) 55552 112 = true := by decide +kernel
private theorem b55664 : rangeCheck (onLeaf checkPlane) 0 55664 = true := more (i:=55552) (j:=112) b55552 t55552 rfl
private theorem t55664 : rangeCheck (onLeaf checkPlane) 55664 112 = true := by decide +kernel
private theorem b55776 : rangeCheck (onLeaf checkPlane) 0 55776 = true := more (i:=55664) (j:=112) b55664 t55664 rfl
private theorem t55776 : rangeCheck (onLeaf checkPlane) 55776 112 = true := by decide +kernel
private theorem b55888 : rangeCheck (onLeaf checkPlane) 0 55888 = true := more (i:=55776) (j:=112) b55776 t55776 rfl
private theorem t55888 : rangeCheck (onLeaf checkPlane) 55888 112 = true := by decide +kernel
private theorem b56000 : rangeCheck (onLeaf checkPlane) 0 56000 = true := more (i:=55888) (j:=112) b55888 t55888 rfl
private theorem t56000 : rangeCheck (onLeaf checkPlane) 56000 112 = true := by decide +kernel
private theorem b56112 : rangeCheck (onLeaf checkPlane) 0 56112 = true := more (i:=56000) (j:=112) b56000 t56000 rfl
private theorem t56112 : rangeCheck (onLeaf checkPlane) 56112 112 = true := by decide +kernel
private theorem b56224 : rangeCheck (onLeaf checkPlane) 0 56224 = true := more (i:=56112) (j:=112) b56112 t56112 rfl
private theorem t56224 : rangeCheck (onLeaf checkPlane) 56224 112 = true := by decide +kernel
private theorem b56336 : rangeCheck (onLeaf checkPlane) 0 56336 = true := more (i:=56224) (j:=112) b56224 t56224 rfl
private theorem t56336 : rangeCheck (onLeaf checkPlane) 56336 112 = true := by decide +kernel
private theorem b56448 : rangeCheck (onLeaf checkPlane) 0 56448 = true := more (i:=56336) (j:=112) b56336 t56336 rfl
private theorem t56448 : rangeCheck (onLeaf checkPlane) 56448 112 = true := by decide +kernel
private theorem b56560 : rangeCheck (onLeaf checkPlane) 0 56560 = true := more (i:=56448) (j:=112) b56448 t56448 rfl
private theorem t56560 : rangeCheck (onLeaf checkPlane) 56560 112 = true := by decide +kernel
private theorem b56672 : rangeCheck (onLeaf checkPlane) 0 56672 = true := more (i:=56560) (j:=112) b56560 t56560 rfl
private theorem t56672 : rangeCheck (onLeaf checkPlane) 56672 112 = true := by decide +kernel
private theorem b56784 : rangeCheck (onLeaf checkPlane) 0 56784 = true := more (i:=56672) (j:=112) b56672 t56672 rfl
private theorem t56784 : rangeCheck (onLeaf checkPlane) 56784 112 = true := by decide +kernel
private theorem b56896 : rangeCheck (onLeaf checkPlane) 0 56896 = true := more (i:=56784) (j:=112) b56784 t56784 rfl
private theorem t56896 : rangeCheck (onLeaf checkPlane) 56896 112 = true := by decide +kernel
private theorem b57008 : rangeCheck (onLeaf checkPlane) 0 57008 = true := more (i:=56896) (j:=112) b56896 t56896 rfl
private theorem t57008 : rangeCheck (onLeaf checkPlane) 57008 112 = true := by decide +kernel
private theorem b57120 : rangeCheck (onLeaf checkPlane) 0 57120 = true := more (i:=57008) (j:=112) b57008 t57008 rfl
private theorem t57120 : rangeCheck (onLeaf checkPlane) 57120 112 = true := by decide +kernel
private theorem b57232 : rangeCheck (onLeaf checkPlane) 0 57232 = true := more (i:=57120) (j:=112) b57120 t57120 rfl
private theorem t57232 : rangeCheck (onLeaf checkPlane) 57232 112 = true := by decide +kernel
private theorem b57344 : rangeCheck (onLeaf checkPlane) 0 57344 = true := more (i:=57232) (j:=112) b57232 t57232 rfl
private theorem t57344 : rangeCheck (onLeaf checkPlane) 57344 112 = true := by decide +kernel
private theorem b57456 : rangeCheck (onLeaf checkPlane) 0 57456 = true := more (i:=57344) (j:=112) b57344 t57344 rfl
private theorem t57456 : rangeCheck (onLeaf checkPlane) 57456 112 = true := by decide +kernel
private theorem b57568 : rangeCheck (onLeaf checkPlane) 0 57568 = true := more (i:=57456) (j:=112) b57456 t57456 rfl
private theorem t57568 : rangeCheck (onLeaf checkPlane) 57568 112 = true := by decide +kernel
private theorem b57680 : rangeCheck (onLeaf checkPlane) 0 57680 = true := more (i:=57568) (j:=112) b57568 t57568 rfl
private theorem t57680 : rangeCheck (onLeaf checkPlane) 57680 112 = true := by decide +kernel
private theorem b57792 : rangeCheck (onLeaf checkPlane) 0 57792 = true := more (i:=57680) (j:=112) b57680 t57680 rfl
private theorem t57792 : rangeCheck (onLeaf checkPlane) 57792 112 = true := by decide +kernel
private theorem b57904 : rangeCheck (onLeaf checkPlane) 0 57904 = true := more (i:=57792) (j:=112) b57792 t57792 rfl
private theorem t57904 : rangeCheck (onLeaf checkPlane) 57904 112 = true := by decide +kernel
private theorem b58016 : rangeCheck (onLeaf checkPlane) 0 58016 = true := more (i:=57904) (j:=112) b57904 t57904 rfl
private theorem t58016 : rangeCheck (onLeaf checkPlane) 58016 112 = true := by decide +kernel
private theorem b58128 : rangeCheck (onLeaf checkPlane) 0 58128 = true := more (i:=58016) (j:=112) b58016 t58016 rfl
private theorem t58128 : rangeCheck (onLeaf checkPlane) 58128 112 = true := by decide +kernel
private theorem b58240 : rangeCheck (onLeaf checkPlane) 0 58240 = true := more (i:=58128) (j:=112) b58128 t58128 rfl
private theorem t58240 : rangeCheck (onLeaf checkPlane) 58240 112 = true := by decide +kernel
private theorem b58352 : rangeCheck (onLeaf checkPlane) 0 58352 = true := more (i:=58240) (j:=112) b58240 t58240 rfl
private theorem t58352 : rangeCheck (onLeaf checkPlane) 58352 112 = true := by decide +kernel
private theorem b58464 : rangeCheck (onLeaf checkPlane) 0 58464 = true := more (i:=58352) (j:=112) b58352 t58352 rfl
private theorem t58464 : rangeCheck (onLeaf checkPlane) 58464 112 = true := by decide +kernel
private theorem b58576 : rangeCheck (onLeaf checkPlane) 0 58576 = true := more (i:=58464) (j:=112) b58464 t58464 rfl
private theorem t58576 : rangeCheck (onLeaf checkPlane) 58576 112 = true := by decide +kernel
private theorem b58688 : rangeCheck (onLeaf checkPlane) 0 58688 = true := more (i:=58576) (j:=112) b58576 t58576 rfl
private theorem t58688 : rangeCheck (onLeaf checkPlane) 58688 112 = true := by decide +kernel
private theorem b58800 : rangeCheck (onLeaf checkPlane) 0 58800 = true := more (i:=58688) (j:=112) b58688 t58688 rfl
private theorem t58800 : rangeCheck (onLeaf checkPlane) 58800 112 = true := by decide +kernel
private theorem b58912 : rangeCheck (onLeaf checkPlane) 0 58912 = true := more (i:=58800) (j:=112) b58800 t58800 rfl
private theorem t58912 : rangeCheck (onLeaf checkPlane) 58912 112 = true := by decide +kernel
private theorem b59024 : rangeCheck (onLeaf checkPlane) 0 59024 = true := more (i:=58912) (j:=112) b58912 t58912 rfl
private theorem t59024 : rangeCheck (onLeaf checkPlane) 59024 112 = true := by decide +kernel
private theorem b59136 : rangeCheck (onLeaf checkPlane) 0 59136 = true := more (i:=59024) (j:=112) b59024 t59024 rfl
private theorem t59136 : rangeCheck (onLeaf checkPlane) 59136 112 = true := by decide +kernel
private theorem b59248 : rangeCheck (onLeaf checkPlane) 0 59248 = true := more (i:=59136) (j:=112) b59136 t59136 rfl
private theorem t59248 : rangeCheck (onLeaf checkPlane) 59248 112 = true := by decide +kernel
private theorem b59360 : rangeCheck (onLeaf checkPlane) 0 59360 = true := more (i:=59248) (j:=112) b59248 t59248 rfl
private theorem t59360 : rangeCheck (onLeaf checkPlane) 59360 112 = true := by decide +kernel
private theorem b59472 : rangeCheck (onLeaf checkPlane) 0 59472 = true := more (i:=59360) (j:=112) b59360 t59360 rfl
private theorem t59472 : rangeCheck (onLeaf checkPlane) 59472 112 = true := by decide +kernel
private theorem b59584 : rangeCheck (onLeaf checkPlane) 0 59584 = true := more (i:=59472) (j:=112) b59472 t59472 rfl
private theorem t59584 : rangeCheck (onLeaf checkPlane) 59584 112 = true := by decide +kernel
private theorem b59696 : rangeCheck (onLeaf checkPlane) 0 59696 = true := more (i:=59584) (j:=112) b59584 t59584 rfl
private theorem t59696 : rangeCheck (onLeaf checkPlane) 59696 112 = true := by decide +kernel
private theorem b59808 : rangeCheck (onLeaf checkPlane) 0 59808 = true := more (i:=59696) (j:=112) b59696 t59696 rfl
private theorem t59808 : rangeCheck (onLeaf checkPlane) 59808 112 = true := by decide +kernel
private theorem b59920 : rangeCheck (onLeaf checkPlane) 0 59920 = true := more (i:=59808) (j:=112) b59808 t59808 rfl
private theorem t59920 : rangeCheck (onLeaf checkPlane) 59920 112 = true := by decide +kernel
private theorem b60032 : rangeCheck (onLeaf checkPlane) 0 60032 = true := more (i:=59920) (j:=112) b59920 t59920 rfl
private theorem t60032 : rangeCheck (onLeaf checkPlane) 60032 112 = true := by decide +kernel
private theorem b60144 : rangeCheck (onLeaf checkPlane) 0 60144 = true := more (i:=60032) (j:=112) b60032 t60032 rfl
private theorem t60144 : rangeCheck (onLeaf checkPlane) 60144 112 = true := by decide +kernel
private theorem b60256 : rangeCheck (onLeaf checkPlane) 0 60256 = true := more (i:=60144) (j:=112) b60144 t60144 rfl
private theorem t60256 : rangeCheck (onLeaf checkPlane) 60256 112 = true := by decide +kernel
private theorem b60368 : rangeCheck (onLeaf checkPlane) 0 60368 = true := more (i:=60256) (j:=112) b60256 t60256 rfl
private theorem t60368 : rangeCheck (onLeaf checkPlane) 60368 112 = true := by decide +kernel
private theorem b60480 : rangeCheck (onLeaf checkPlane) 0 60480 = true := more (i:=60368) (j:=112) b60368 t60368 rfl
private theorem t60480 : rangeCheck (onLeaf checkPlane) 60480 112 = true := by decide +kernel
private theorem b60592 : rangeCheck (onLeaf checkPlane) 0 60592 = true := more (i:=60480) (j:=112) b60480 t60480 rfl
private theorem t60592 : rangeCheck (onLeaf checkPlane) 60592 112 = true := by decide +kernel
private theorem b60704 : rangeCheck (onLeaf checkPlane) 0 60704 = true := more (i:=60592) (j:=112) b60592 t60592 rfl
private theorem t60704 : rangeCheck (onLeaf checkPlane) 60704 112 = true := by decide +kernel
private theorem b60816 : rangeCheck (onLeaf checkPlane) 0 60816 = true := more (i:=60704) (j:=112) b60704 t60704 rfl
private theorem t60816 : rangeCheck (onLeaf checkPlane) 60816 112 = true := by decide +kernel
private theorem b60928 : rangeCheck (onLeaf checkPlane) 0 60928 = true := more (i:=60816) (j:=112) b60816 t60816 rfl
private theorem t60928 : rangeCheck (onLeaf checkPlane) 60928 112 = true := by decide +kernel
private theorem b61040 : rangeCheck (onLeaf checkPlane) 0 61040 = true := more (i:=60928) (j:=112) b60928 t60928 rfl
private theorem t61040 : rangeCheck (onLeaf checkPlane) 61040 112 = true := by decide +kernel
private theorem b61152 : rangeCheck (onLeaf checkPlane) 0 61152 = true := more (i:=61040) (j:=112) b61040 t61040 rfl
private theorem t61152 : rangeCheck (onLeaf checkPlane) 61152 112 = true := by decide +kernel
private theorem b61264 : rangeCheck (onLeaf checkPlane) 0 61264 = true := more (i:=61152) (j:=112) b61152 t61152 rfl
private theorem t61264 : rangeCheck (onLeaf checkPlane) 61264 112 = true := by decide +kernel
private theorem b61376 : rangeCheck (onLeaf checkPlane) 0 61376 = true := more (i:=61264) (j:=112) b61264 t61264 rfl
private theorem t61376 : rangeCheck (onLeaf checkPlane) 61376 112 = true := by decide +kernel
private theorem b61488 : rangeCheck (onLeaf checkPlane) 0 61488 = true := more (i:=61376) (j:=112) b61376 t61376 rfl
private theorem t61488 : rangeCheck (onLeaf checkPlane) 61488 112 = true := by decide +kernel
private theorem b61600 : rangeCheck (onLeaf checkPlane) 0 61600 = true := more (i:=61488) (j:=112) b61488 t61488 rfl
private theorem t61600 : rangeCheck (onLeaf checkPlane) 61600 112 = true := by decide +kernel
private theorem b61712 : rangeCheck (onLeaf checkPlane) 0 61712 = true := more (i:=61600) (j:=112) b61600 t61600 rfl
private theorem t61712 : rangeCheck (onLeaf checkPlane) 61712 112 = true := by decide +kernel
private theorem b61824 : rangeCheck (onLeaf checkPlane) 0 61824 = true := more (i:=61712) (j:=112) b61712 t61712 rfl
private theorem t61824 : rangeCheck (onLeaf checkPlane) 61824 112 = true := by decide +kernel
private theorem b61936 : rangeCheck (onLeaf checkPlane) 0 61936 = true := more (i:=61824) (j:=112) b61824 t61824 rfl
private theorem t61936 : rangeCheck (onLeaf checkPlane) 61936 112 = true := by decide +kernel
private theorem b62048 : rangeCheck (onLeaf checkPlane) 0 62048 = true := more (i:=61936) (j:=112) b61936 t61936 rfl
private theorem t62048 : rangeCheck (onLeaf checkPlane) 62048 112 = true := by decide +kernel
private theorem b62160 : rangeCheck (onLeaf checkPlane) 0 62160 = true := more (i:=62048) (j:=112) b62048 t62048 rfl
private theorem t62160 : rangeCheck (onLeaf checkPlane) 62160 112 = true := by decide +kernel
private theorem b62272 : rangeCheck (onLeaf checkPlane) 0 62272 = true := more (i:=62160) (j:=112) b62160 t62160 rfl
private theorem t62272 : rangeCheck (onLeaf checkPlane) 62272 112 = true := by decide +kernel
private theorem b62384 : rangeCheck (onLeaf checkPlane) 0 62384 = true := more (i:=62272) (j:=112) b62272 t62272 rfl
private theorem t62384 : rangeCheck (onLeaf checkPlane) 62384 112 = true := by decide +kernel
private theorem b62496 : rangeCheck (onLeaf checkPlane) 0 62496 = true := more (i:=62384) (j:=112) b62384 t62384 rfl
private theorem t62496 : rangeCheck (onLeaf checkPlane) 62496 112 = true := by decide +kernel
private theorem b62608 : rangeCheck (onLeaf checkPlane) 0 62608 = true := more (i:=62496) (j:=112) b62496 t62496 rfl
private theorem t62608 : rangeCheck (onLeaf checkPlane) 62608 112 = true := by decide +kernel
private theorem b62720 : rangeCheck (onLeaf checkPlane) 0 62720 = true := more (i:=62608) (j:=112) b62608 t62608 rfl
private theorem t62720 : rangeCheck (onLeaf checkPlane) 62720 112 = true := by decide +kernel
private theorem b62832 : rangeCheck (onLeaf checkPlane) 0 62832 = true := more (i:=62720) (j:=112) b62720 t62720 rfl
private theorem t62832 : rangeCheck (onLeaf checkPlane) 62832 112 = true := by decide +kernel
private theorem b62944 : rangeCheck (onLeaf checkPlane) 0 62944 = true := more (i:=62832) (j:=112) b62832 t62832 rfl
private theorem t62944 : rangeCheck (onLeaf checkPlane) 62944 112 = true := by decide +kernel
private theorem b63056 : rangeCheck (onLeaf checkPlane) 0 63056 = true := more (i:=62944) (j:=112) b62944 t62944 rfl
private theorem t63056 : rangeCheck (onLeaf checkPlane) 63056 112 = true := by decide +kernel
private theorem b63168 : rangeCheck (onLeaf checkPlane) 0 63168 = true := more (i:=63056) (j:=112) b63056 t63056 rfl
private theorem t63168 : rangeCheck (onLeaf checkPlane) 63168 112 = true := by decide +kernel
private theorem b63280 : rangeCheck (onLeaf checkPlane) 0 63280 = true := more (i:=63168) (j:=112) b63168 t63168 rfl
private theorem t63280 : rangeCheck (onLeaf checkPlane) 63280 112 = true := by decide +kernel
private theorem b63392 : rangeCheck (onLeaf checkPlane) 0 63392 = true := more (i:=63280) (j:=112) b63280 t63280 rfl
private theorem t63392 : rangeCheck (onLeaf checkPlane) 63392 112 = true := by decide +kernel
private theorem b63504 : rangeCheck (onLeaf checkPlane) 0 63504 = true := more (i:=63392) (j:=112) b63392 t63392 rfl
private theorem t63504 : rangeCheck (onLeaf checkPlane) 63504 112 = true := by decide +kernel
private theorem b63616 : rangeCheck (onLeaf checkPlane) 0 63616 = true := more (i:=63504) (j:=112) b63504 t63504 rfl
private theorem t63616 : rangeCheck (onLeaf checkPlane) 63616 112 = true := by decide +kernel
private theorem b63728 : rangeCheck (onLeaf checkPlane) 0 63728 = true := more (i:=63616) (j:=112) b63616 t63616 rfl
private theorem t63728 : rangeCheck (onLeaf checkPlane) 63728 112 = true := by decide +kernel
private theorem b63840 : rangeCheck (onLeaf checkPlane) 0 63840 = true := more (i:=63728) (j:=112) b63728 t63728 rfl
private theorem t63840 : rangeCheck (onLeaf checkPlane) 63840 112 = true := by decide +kernel
private theorem b63952 : rangeCheck (onLeaf checkPlane) 0 63952 = true := more (i:=63840) (j:=112) b63840 t63840 rfl
private theorem t63952 : rangeCheck (onLeaf checkPlane) 63952 112 = true := by decide +kernel
private theorem b64064 : rangeCheck (onLeaf checkPlane) 0 64064 = true := more (i:=63952) (j:=112) b63952 t63952 rfl
private theorem t64064 : rangeCheck (onLeaf checkPlane) 64064 112 = true := by decide +kernel
private theorem b64176 : rangeCheck (onLeaf checkPlane) 0 64176 = true := more (i:=64064) (j:=112) b64064 t64064 rfl
private theorem t64176 : rangeCheck (onLeaf checkPlane) 64176 112 = true := by decide +kernel
private theorem b64288 : rangeCheck (onLeaf checkPlane) 0 64288 = true := more (i:=64176) (j:=112) b64176 t64176 rfl
private theorem t64288 : rangeCheck (onLeaf checkPlane) 64288 112 = true := by decide +kernel
private theorem b64400 : rangeCheck (onLeaf checkPlane) 0 64400 = true := more (i:=64288) (j:=112) b64288 t64288 rfl
private theorem t64400 : rangeCheck (onLeaf checkPlane) 64400 112 = true := by decide +kernel
private theorem b64512 : rangeCheck (onLeaf checkPlane) 0 64512 = true := more (i:=64400) (j:=112) b64400 t64400 rfl
private theorem t64512 : rangeCheck (onLeaf checkPlane) 64512 112 = true := by decide +kernel
private theorem b64624 : rangeCheck (onLeaf checkPlane) 0 64624 = true := more (i:=64512) (j:=112) b64512 t64512 rfl
private theorem t64624 : rangeCheck (onLeaf checkPlane) 64624 112 = true := by decide +kernel
private theorem b64736 : rangeCheck (onLeaf checkPlane) 0 64736 = true := more (i:=64624) (j:=112) b64624 t64624 rfl
private theorem t64736 : rangeCheck (onLeaf checkPlane) 64736 112 = true := by decide +kernel
private theorem b64848 : rangeCheck (onLeaf checkPlane) 0 64848 = true := more (i:=64736) (j:=112) b64736 t64736 rfl
private theorem t64848 : rangeCheck (onLeaf checkPlane) 64848 112 = true := by decide +kernel
private theorem b64960 : rangeCheck (onLeaf checkPlane) 0 64960 = true := more (i:=64848) (j:=112) b64848 t64848 rfl
private theorem t64960 : rangeCheck (onLeaf checkPlane) 64960 112 = true := by decide +kernel
private theorem b65072 : rangeCheck (onLeaf checkPlane) 0 65072 = true := more (i:=64960) (j:=112) b64960 t64960 rfl
private theorem t65072 : rangeCheck (onLeaf checkPlane) 65072 64 = true := by decide +kernel
private theorem b65136 : rangeCheck (onLeaf checkPlane) 0 65136 = true := more (i:=65072) (j:=64) b65072 t65072 rfl
theorem PlaneChecks_ok (i : Nat) (hi : i < 65136) : (onLeaf checkPlane) i = true :=
  range_ok b65136 i (Nat.zero_le i) (by omega)
#print axioms PlaneChecks_ok
end Forest
