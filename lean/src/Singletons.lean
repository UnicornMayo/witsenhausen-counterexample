import Single
namespace Forest
set_option maxRecDepth 7000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem t0 : rangeCheck (singleton) 0 140 = true := by decide +kernel
private theorem b140 : rangeCheck (singleton) 0 140 = true := more (i:=0) (j:=140) (by rfl) t0 rfl
private theorem t140 : rangeCheck (singleton) 140 140 = true := by decide +kernel
private theorem b280 : rangeCheck (singleton) 0 280 = true := more (i:=140) (j:=140) b140 t140 rfl
private theorem t280 : rangeCheck (singleton) 280 140 = true := by decide +kernel
private theorem b420 : rangeCheck (singleton) 0 420 = true := more (i:=280) (j:=140) b280 t280 rfl
private theorem t420 : rangeCheck (singleton) 420 140 = true := by decide +kernel
private theorem b560 : rangeCheck (singleton) 0 560 = true := more (i:=420) (j:=140) b420 t420 rfl
private theorem t560 : rangeCheck (singleton) 560 140 = true := by decide +kernel
private theorem b700 : rangeCheck (singleton) 0 700 = true := more (i:=560) (j:=140) b560 t560 rfl
private theorem t700 : rangeCheck (singleton) 700 140 = true := by decide +kernel
private theorem b840 : rangeCheck (singleton) 0 840 = true := more (i:=700) (j:=140) b700 t700 rfl
private theorem t840 : rangeCheck (singleton) 840 140 = true := by decide +kernel
private theorem b980 : rangeCheck (singleton) 0 980 = true := more (i:=840) (j:=140) b840 t840 rfl
private theorem t980 : rangeCheck (singleton) 980 140 = true := by decide +kernel
private theorem b1120 : rangeCheck (singleton) 0 1120 = true := more (i:=980) (j:=140) b980 t980 rfl
private theorem t1120 : rangeCheck (singleton) 1120 140 = true := by decide +kernel
private theorem b1260 : rangeCheck (singleton) 0 1260 = true := more (i:=1120) (j:=140) b1120 t1120 rfl
private theorem t1260 : rangeCheck (singleton) 1260 140 = true := by decide +kernel
private theorem b1400 : rangeCheck (singleton) 0 1400 = true := more (i:=1260) (j:=140) b1260 t1260 rfl
private theorem t1400 : rangeCheck (singleton) 1400 140 = true := by decide +kernel
private theorem b1540 : rangeCheck (singleton) 0 1540 = true := more (i:=1400) (j:=140) b1400 t1400 rfl
private theorem t1540 : rangeCheck (singleton) 1540 140 = true := by decide +kernel
private theorem b1680 : rangeCheck (singleton) 0 1680 = true := more (i:=1540) (j:=140) b1540 t1540 rfl
private theorem t1680 : rangeCheck (singleton) 1680 140 = true := by decide +kernel
private theorem b1820 : rangeCheck (singleton) 0 1820 = true := more (i:=1680) (j:=140) b1680 t1680 rfl
private theorem t1820 : rangeCheck (singleton) 1820 140 = true := by decide +kernel
private theorem b1960 : rangeCheck (singleton) 0 1960 = true := more (i:=1820) (j:=140) b1820 t1820 rfl
private theorem t1960 : rangeCheck (singleton) 1960 140 = true := by decide +kernel
private theorem b2100 : rangeCheck (singleton) 0 2100 = true := more (i:=1960) (j:=140) b1960 t1960 rfl
private theorem t2100 : rangeCheck (singleton) 2100 140 = true := by decide +kernel
private theorem b2240 : rangeCheck (singleton) 0 2240 = true := more (i:=2100) (j:=140) b2100 t2100 rfl
private theorem t2240 : rangeCheck (singleton) 2240 140 = true := by decide +kernel
private theorem b2380 : rangeCheck (singleton) 0 2380 = true := more (i:=2240) (j:=140) b2240 t2240 rfl
private theorem t2380 : rangeCheck (singleton) 2380 140 = true := by decide +kernel
private theorem b2520 : rangeCheck (singleton) 0 2520 = true := more (i:=2380) (j:=140) b2380 t2380 rfl
private theorem t2520 : rangeCheck (singleton) 2520 140 = true := by decide +kernel
private theorem b2660 : rangeCheck (singleton) 0 2660 = true := more (i:=2520) (j:=140) b2520 t2520 rfl
private theorem t2660 : rangeCheck (singleton) 2660 140 = true := by decide +kernel
private theorem b2800 : rangeCheck (singleton) 0 2800 = true := more (i:=2660) (j:=140) b2660 t2660 rfl
private theorem t2800 : rangeCheck (singleton) 2800 140 = true := by decide +kernel
private theorem b2940 : rangeCheck (singleton) 0 2940 = true := more (i:=2800) (j:=140) b2800 t2800 rfl
private theorem t2940 : rangeCheck (singleton) 2940 140 = true := by decide +kernel
private theorem b3080 : rangeCheck (singleton) 0 3080 = true := more (i:=2940) (j:=140) b2940 t2940 rfl
private theorem t3080 : rangeCheck (singleton) 3080 140 = true := by decide +kernel
private theorem b3220 : rangeCheck (singleton) 0 3220 = true := more (i:=3080) (j:=140) b3080 t3080 rfl
private theorem t3220 : rangeCheck (singleton) 3220 140 = true := by decide +kernel
private theorem b3360 : rangeCheck (singleton) 0 3360 = true := more (i:=3220) (j:=140) b3220 t3220 rfl
private theorem t3360 : rangeCheck (singleton) 3360 140 = true := by decide +kernel
private theorem b3500 : rangeCheck (singleton) 0 3500 = true := more (i:=3360) (j:=140) b3360 t3360 rfl
private theorem t3500 : rangeCheck (singleton) 3500 140 = true := by decide +kernel
private theorem b3640 : rangeCheck (singleton) 0 3640 = true := more (i:=3500) (j:=140) b3500 t3500 rfl
private theorem t3640 : rangeCheck (singleton) 3640 140 = true := by decide +kernel
private theorem b3780 : rangeCheck (singleton) 0 3780 = true := more (i:=3640) (j:=140) b3640 t3640 rfl
private theorem t3780 : rangeCheck (singleton) 3780 140 = true := by decide +kernel
private theorem b3920 : rangeCheck (singleton) 0 3920 = true := more (i:=3780) (j:=140) b3780 t3780 rfl
private theorem t3920 : rangeCheck (singleton) 3920 140 = true := by decide +kernel
private theorem b4060 : rangeCheck (singleton) 0 4060 = true := more (i:=3920) (j:=140) b3920 t3920 rfl
private theorem t4060 : rangeCheck (singleton) 4060 140 = true := by decide +kernel
private theorem b4200 : rangeCheck (singleton) 0 4200 = true := more (i:=4060) (j:=140) b4060 t4060 rfl
private theorem t4200 : rangeCheck (singleton) 4200 140 = true := by decide +kernel
private theorem b4340 : rangeCheck (singleton) 0 4340 = true := more (i:=4200) (j:=140) b4200 t4200 rfl
private theorem t4340 : rangeCheck (singleton) 4340 140 = true := by decide +kernel
private theorem b4480 : rangeCheck (singleton) 0 4480 = true := more (i:=4340) (j:=140) b4340 t4340 rfl
private theorem t4480 : rangeCheck (singleton) 4480 140 = true := by decide +kernel
private theorem b4620 : rangeCheck (singleton) 0 4620 = true := more (i:=4480) (j:=140) b4480 t4480 rfl
private theorem t4620 : rangeCheck (singleton) 4620 140 = true := by decide +kernel
private theorem b4760 : rangeCheck (singleton) 0 4760 = true := more (i:=4620) (j:=140) b4620 t4620 rfl
private theorem t4760 : rangeCheck (singleton) 4760 140 = true := by decide +kernel
private theorem b4900 : rangeCheck (singleton) 0 4900 = true := more (i:=4760) (j:=140) b4760 t4760 rfl
private theorem t4900 : rangeCheck (singleton) 4900 140 = true := by decide +kernel
private theorem b5040 : rangeCheck (singleton) 0 5040 = true := more (i:=4900) (j:=140) b4900 t4900 rfl
private theorem t5040 : rangeCheck (singleton) 5040 140 = true := by decide +kernel
private theorem b5180 : rangeCheck (singleton) 0 5180 = true := more (i:=5040) (j:=140) b5040 t5040 rfl
private theorem t5180 : rangeCheck (singleton) 5180 140 = true := by decide +kernel
private theorem b5320 : rangeCheck (singleton) 0 5320 = true := more (i:=5180) (j:=140) b5180 t5180 rfl
private theorem t5320 : rangeCheck (singleton) 5320 140 = true := by decide +kernel
private theorem b5460 : rangeCheck (singleton) 0 5460 = true := more (i:=5320) (j:=140) b5320 t5320 rfl
private theorem t5460 : rangeCheck (singleton) 5460 140 = true := by decide +kernel
private theorem b5600 : rangeCheck (singleton) 0 5600 = true := more (i:=5460) (j:=140) b5460 t5460 rfl
private theorem t5600 : rangeCheck (singleton) 5600 140 = true := by decide +kernel
private theorem b5740 : rangeCheck (singleton) 0 5740 = true := more (i:=5600) (j:=140) b5600 t5600 rfl
private theorem t5740 : rangeCheck (singleton) 5740 140 = true := by decide +kernel
private theorem b5880 : rangeCheck (singleton) 0 5880 = true := more (i:=5740) (j:=140) b5740 t5740 rfl
private theorem t5880 : rangeCheck (singleton) 5880 140 = true := by decide +kernel
private theorem b6020 : rangeCheck (singleton) 0 6020 = true := more (i:=5880) (j:=140) b5880 t5880 rfl
private theorem t6020 : rangeCheck (singleton) 6020 140 = true := by decide +kernel
private theorem b6160 : rangeCheck (singleton) 0 6160 = true := more (i:=6020) (j:=140) b6020 t6020 rfl
private theorem t6160 : rangeCheck (singleton) 6160 140 = true := by decide +kernel
private theorem b6300 : rangeCheck (singleton) 0 6300 = true := more (i:=6160) (j:=140) b6160 t6160 rfl
private theorem t6300 : rangeCheck (singleton) 6300 140 = true := by decide +kernel
private theorem b6440 : rangeCheck (singleton) 0 6440 = true := more (i:=6300) (j:=140) b6300 t6300 rfl
private theorem t6440 : rangeCheck (singleton) 6440 140 = true := by decide +kernel
private theorem b6580 : rangeCheck (singleton) 0 6580 = true := more (i:=6440) (j:=140) b6440 t6440 rfl
private theorem t6580 : rangeCheck (singleton) 6580 140 = true := by decide +kernel
private theorem b6720 : rangeCheck (singleton) 0 6720 = true := more (i:=6580) (j:=140) b6580 t6580 rfl
private theorem t6720 : rangeCheck (singleton) 6720 140 = true := by decide +kernel
private theorem b6860 : rangeCheck (singleton) 0 6860 = true := more (i:=6720) (j:=140) b6720 t6720 rfl
private theorem t6860 : rangeCheck (singleton) 6860 140 = true := by decide +kernel
private theorem b7000 : rangeCheck (singleton) 0 7000 = true := more (i:=6860) (j:=140) b6860 t6860 rfl
private theorem t7000 : rangeCheck (singleton) 7000 140 = true := by decide +kernel
private theorem b7140 : rangeCheck (singleton) 0 7140 = true := more (i:=7000) (j:=140) b7000 t7000 rfl
private theorem t7140 : rangeCheck (singleton) 7140 140 = true := by decide +kernel
private theorem b7280 : rangeCheck (singleton) 0 7280 = true := more (i:=7140) (j:=140) b7140 t7140 rfl
private theorem t7280 : rangeCheck (singleton) 7280 140 = true := by decide +kernel
private theorem b7420 : rangeCheck (singleton) 0 7420 = true := more (i:=7280) (j:=140) b7280 t7280 rfl
private theorem t7420 : rangeCheck (singleton) 7420 140 = true := by decide +kernel
private theorem b7560 : rangeCheck (singleton) 0 7560 = true := more (i:=7420) (j:=140) b7420 t7420 rfl
private theorem t7560 : rangeCheck (singleton) 7560 140 = true := by decide +kernel
private theorem b7700 : rangeCheck (singleton) 0 7700 = true := more (i:=7560) (j:=140) b7560 t7560 rfl
private theorem t7700 : rangeCheck (singleton) 7700 140 = true := by decide +kernel
private theorem b7840 : rangeCheck (singleton) 0 7840 = true := more (i:=7700) (j:=140) b7700 t7700 rfl
private theorem t7840 : rangeCheck (singleton) 7840 140 = true := by decide +kernel
private theorem b7980 : rangeCheck (singleton) 0 7980 = true := more (i:=7840) (j:=140) b7840 t7840 rfl
private theorem t7980 : rangeCheck (singleton) 7980 140 = true := by decide +kernel
private theorem b8120 : rangeCheck (singleton) 0 8120 = true := more (i:=7980) (j:=140) b7980 t7980 rfl
private theorem t8120 : rangeCheck (singleton) 8120 140 = true := by decide +kernel
private theorem b8260 : rangeCheck (singleton) 0 8260 = true := more (i:=8120) (j:=140) b8120 t8120 rfl
private theorem t8260 : rangeCheck (singleton) 8260 140 = true := by decide +kernel
private theorem b8400 : rangeCheck (singleton) 0 8400 = true := more (i:=8260) (j:=140) b8260 t8260 rfl
private theorem t8400 : rangeCheck (singleton) 8400 140 = true := by decide +kernel
private theorem b8540 : rangeCheck (singleton) 0 8540 = true := more (i:=8400) (j:=140) b8400 t8400 rfl
private theorem t8540 : rangeCheck (singleton) 8540 140 = true := by decide +kernel
private theorem b8680 : rangeCheck (singleton) 0 8680 = true := more (i:=8540) (j:=140) b8540 t8540 rfl
private theorem t8680 : rangeCheck (singleton) 8680 140 = true := by decide +kernel
private theorem b8820 : rangeCheck (singleton) 0 8820 = true := more (i:=8680) (j:=140) b8680 t8680 rfl
private theorem t8820 : rangeCheck (singleton) 8820 140 = true := by decide +kernel
private theorem b8960 : rangeCheck (singleton) 0 8960 = true := more (i:=8820) (j:=140) b8820 t8820 rfl
private theorem t8960 : rangeCheck (singleton) 8960 140 = true := by decide +kernel
private theorem b9100 : rangeCheck (singleton) 0 9100 = true := more (i:=8960) (j:=140) b8960 t8960 rfl
private theorem t9100 : rangeCheck (singleton) 9100 140 = true := by decide +kernel
private theorem b9240 : rangeCheck (singleton) 0 9240 = true := more (i:=9100) (j:=140) b9100 t9100 rfl
private theorem t9240 : rangeCheck (singleton) 9240 140 = true := by decide +kernel
private theorem b9380 : rangeCheck (singleton) 0 9380 = true := more (i:=9240) (j:=140) b9240 t9240 rfl
private theorem t9380 : rangeCheck (singleton) 9380 140 = true := by decide +kernel
private theorem b9520 : rangeCheck (singleton) 0 9520 = true := more (i:=9380) (j:=140) b9380 t9380 rfl
private theorem t9520 : rangeCheck (singleton) 9520 140 = true := by decide +kernel
private theorem b9660 : rangeCheck (singleton) 0 9660 = true := more (i:=9520) (j:=140) b9520 t9520 rfl
private theorem t9660 : rangeCheck (singleton) 9660 140 = true := by decide +kernel
private theorem b9800 : rangeCheck (singleton) 0 9800 = true := more (i:=9660) (j:=140) b9660 t9660 rfl
private theorem t9800 : rangeCheck (singleton) 9800 140 = true := by decide +kernel
private theorem b9940 : rangeCheck (singleton) 0 9940 = true := more (i:=9800) (j:=140) b9800 t9800 rfl
private theorem t9940 : rangeCheck (singleton) 9940 140 = true := by decide +kernel
private theorem b10080 : rangeCheck (singleton) 0 10080 = true := more (i:=9940) (j:=140) b9940 t9940 rfl
private theorem t10080 : rangeCheck (singleton) 10080 140 = true := by decide +kernel
private theorem b10220 : rangeCheck (singleton) 0 10220 = true := more (i:=10080) (j:=140) b10080 t10080 rfl
private theorem t10220 : rangeCheck (singleton) 10220 140 = true := by decide +kernel
private theorem b10360 : rangeCheck (singleton) 0 10360 = true := more (i:=10220) (j:=140) b10220 t10220 rfl
private theorem t10360 : rangeCheck (singleton) 10360 140 = true := by decide +kernel
private theorem b10500 : rangeCheck (singleton) 0 10500 = true := more (i:=10360) (j:=140) b10360 t10360 rfl
private theorem t10500 : rangeCheck (singleton) 10500 140 = true := by decide +kernel
private theorem b10640 : rangeCheck (singleton) 0 10640 = true := more (i:=10500) (j:=140) b10500 t10500 rfl
private theorem t10640 : rangeCheck (singleton) 10640 140 = true := by decide +kernel
private theorem b10780 : rangeCheck (singleton) 0 10780 = true := more (i:=10640) (j:=140) b10640 t10640 rfl
private theorem t10780 : rangeCheck (singleton) 10780 140 = true := by decide +kernel
private theorem b10920 : rangeCheck (singleton) 0 10920 = true := more (i:=10780) (j:=140) b10780 t10780 rfl
private theorem t10920 : rangeCheck (singleton) 10920 140 = true := by decide +kernel
private theorem b11060 : rangeCheck (singleton) 0 11060 = true := more (i:=10920) (j:=140) b10920 t10920 rfl
private theorem t11060 : rangeCheck (singleton) 11060 140 = true := by decide +kernel
private theorem b11200 : rangeCheck (singleton) 0 11200 = true := more (i:=11060) (j:=140) b11060 t11060 rfl
private theorem t11200 : rangeCheck (singleton) 11200 140 = true := by decide +kernel
private theorem b11340 : rangeCheck (singleton) 0 11340 = true := more (i:=11200) (j:=140) b11200 t11200 rfl
private theorem t11340 : rangeCheck (singleton) 11340 140 = true := by decide +kernel
private theorem b11480 : rangeCheck (singleton) 0 11480 = true := more (i:=11340) (j:=140) b11340 t11340 rfl
private theorem t11480 : rangeCheck (singleton) 11480 140 = true := by decide +kernel
private theorem b11620 : rangeCheck (singleton) 0 11620 = true := more (i:=11480) (j:=140) b11480 t11480 rfl
private theorem t11620 : rangeCheck (singleton) 11620 140 = true := by decide +kernel
private theorem b11760 : rangeCheck (singleton) 0 11760 = true := more (i:=11620) (j:=140) b11620 t11620 rfl
private theorem t11760 : rangeCheck (singleton) 11760 140 = true := by decide +kernel
private theorem b11900 : rangeCheck (singleton) 0 11900 = true := more (i:=11760) (j:=140) b11760 t11760 rfl
private theorem t11900 : rangeCheck (singleton) 11900 140 = true := by decide +kernel
private theorem b12040 : rangeCheck (singleton) 0 12040 = true := more (i:=11900) (j:=140) b11900 t11900 rfl
private theorem t12040 : rangeCheck (singleton) 12040 140 = true := by decide +kernel
private theorem b12180 : rangeCheck (singleton) 0 12180 = true := more (i:=12040) (j:=140) b12040 t12040 rfl
private theorem t12180 : rangeCheck (singleton) 12180 140 = true := by decide +kernel
private theorem b12320 : rangeCheck (singleton) 0 12320 = true := more (i:=12180) (j:=140) b12180 t12180 rfl
private theorem t12320 : rangeCheck (singleton) 12320 140 = true := by decide +kernel
private theorem b12460 : rangeCheck (singleton) 0 12460 = true := more (i:=12320) (j:=140) b12320 t12320 rfl
private theorem t12460 : rangeCheck (singleton) 12460 140 = true := by decide +kernel
private theorem b12600 : rangeCheck (singleton) 0 12600 = true := more (i:=12460) (j:=140) b12460 t12460 rfl
private theorem t12600 : rangeCheck (singleton) 12600 140 = true := by decide +kernel
private theorem b12740 : rangeCheck (singleton) 0 12740 = true := more (i:=12600) (j:=140) b12600 t12600 rfl
private theorem t12740 : rangeCheck (singleton) 12740 140 = true := by decide +kernel
private theorem b12880 : rangeCheck (singleton) 0 12880 = true := more (i:=12740) (j:=140) b12740 t12740 rfl
private theorem t12880 : rangeCheck (singleton) 12880 140 = true := by decide +kernel
private theorem b13020 : rangeCheck (singleton) 0 13020 = true := more (i:=12880) (j:=140) b12880 t12880 rfl
private theorem t13020 : rangeCheck (singleton) 13020 140 = true := by decide +kernel
private theorem b13160 : rangeCheck (singleton) 0 13160 = true := more (i:=13020) (j:=140) b13020 t13020 rfl
private theorem t13160 : rangeCheck (singleton) 13160 140 = true := by decide +kernel
private theorem b13300 : rangeCheck (singleton) 0 13300 = true := more (i:=13160) (j:=140) b13160 t13160 rfl
private theorem t13300 : rangeCheck (singleton) 13300 140 = true := by decide +kernel
private theorem b13440 : rangeCheck (singleton) 0 13440 = true := more (i:=13300) (j:=140) b13300 t13300 rfl
private theorem t13440 : rangeCheck (singleton) 13440 140 = true := by decide +kernel
private theorem b13580 : rangeCheck (singleton) 0 13580 = true := more (i:=13440) (j:=140) b13440 t13440 rfl
private theorem t13580 : rangeCheck (singleton) 13580 140 = true := by decide +kernel
private theorem b13720 : rangeCheck (singleton) 0 13720 = true := more (i:=13580) (j:=140) b13580 t13580 rfl
private theorem t13720 : rangeCheck (singleton) 13720 140 = true := by decide +kernel
private theorem b13860 : rangeCheck (singleton) 0 13860 = true := more (i:=13720) (j:=140) b13720 t13720 rfl
private theorem t13860 : rangeCheck (singleton) 13860 140 = true := by decide +kernel
private theorem b14000 : rangeCheck (singleton) 0 14000 = true := more (i:=13860) (j:=140) b13860 t13860 rfl
private theorem t14000 : rangeCheck (singleton) 14000 140 = true := by decide +kernel
private theorem b14140 : rangeCheck (singleton) 0 14140 = true := more (i:=14000) (j:=140) b14000 t14000 rfl
private theorem t14140 : rangeCheck (singleton) 14140 140 = true := by decide +kernel
private theorem b14280 : rangeCheck (singleton) 0 14280 = true := more (i:=14140) (j:=140) b14140 t14140 rfl
private theorem t14280 : rangeCheck (singleton) 14280 140 = true := by decide +kernel
private theorem b14420 : rangeCheck (singleton) 0 14420 = true := more (i:=14280) (j:=140) b14280 t14280 rfl
private theorem t14420 : rangeCheck (singleton) 14420 140 = true := by decide +kernel
private theorem b14560 : rangeCheck (singleton) 0 14560 = true := more (i:=14420) (j:=140) b14420 t14420 rfl
private theorem t14560 : rangeCheck (singleton) 14560 140 = true := by decide +kernel
private theorem b14700 : rangeCheck (singleton) 0 14700 = true := more (i:=14560) (j:=140) b14560 t14560 rfl
private theorem t14700 : rangeCheck (singleton) 14700 140 = true := by decide +kernel
private theorem b14840 : rangeCheck (singleton) 0 14840 = true := more (i:=14700) (j:=140) b14700 t14700 rfl
private theorem t14840 : rangeCheck (singleton) 14840 140 = true := by decide +kernel
private theorem b14980 : rangeCheck (singleton) 0 14980 = true := more (i:=14840) (j:=140) b14840 t14840 rfl
private theorem t14980 : rangeCheck (singleton) 14980 140 = true := by decide +kernel
private theorem b15120 : rangeCheck (singleton) 0 15120 = true := more (i:=14980) (j:=140) b14980 t14980 rfl
private theorem t15120 : rangeCheck (singleton) 15120 140 = true := by decide +kernel
private theorem b15260 : rangeCheck (singleton) 0 15260 = true := more (i:=15120) (j:=140) b15120 t15120 rfl
private theorem t15260 : rangeCheck (singleton) 15260 140 = true := by decide +kernel
private theorem b15400 : rangeCheck (singleton) 0 15400 = true := more (i:=15260) (j:=140) b15260 t15260 rfl
private theorem t15400 : rangeCheck (singleton) 15400 140 = true := by decide +kernel
private theorem b15540 : rangeCheck (singleton) 0 15540 = true := more (i:=15400) (j:=140) b15400 t15400 rfl
private theorem t15540 : rangeCheck (singleton) 15540 140 = true := by decide +kernel
private theorem b15680 : rangeCheck (singleton) 0 15680 = true := more (i:=15540) (j:=140) b15540 t15540 rfl
private theorem t15680 : rangeCheck (singleton) 15680 140 = true := by decide +kernel
private theorem b15820 : rangeCheck (singleton) 0 15820 = true := more (i:=15680) (j:=140) b15680 t15680 rfl
private theorem t15820 : rangeCheck (singleton) 15820 140 = true := by decide +kernel
private theorem b15960 : rangeCheck (singleton) 0 15960 = true := more (i:=15820) (j:=140) b15820 t15820 rfl
private theorem t15960 : rangeCheck (singleton) 15960 140 = true := by decide +kernel
private theorem b16100 : rangeCheck (singleton) 0 16100 = true := more (i:=15960) (j:=140) b15960 t15960 rfl
private theorem t16100 : rangeCheck (singleton) 16100 140 = true := by decide +kernel
private theorem b16240 : rangeCheck (singleton) 0 16240 = true := more (i:=16100) (j:=140) b16100 t16100 rfl
private theorem t16240 : rangeCheck (singleton) 16240 140 = true := by decide +kernel
private theorem b16380 : rangeCheck (singleton) 0 16380 = true := more (i:=16240) (j:=140) b16240 t16240 rfl
private theorem t16380 : rangeCheck (singleton) 16380 140 = true := by decide +kernel
private theorem b16520 : rangeCheck (singleton) 0 16520 = true := more (i:=16380) (j:=140) b16380 t16380 rfl
private theorem t16520 : rangeCheck (singleton) 16520 140 = true := by decide +kernel
private theorem b16660 : rangeCheck (singleton) 0 16660 = true := more (i:=16520) (j:=140) b16520 t16520 rfl
private theorem t16660 : rangeCheck (singleton) 16660 140 = true := by decide +kernel
private theorem b16800 : rangeCheck (singleton) 0 16800 = true := more (i:=16660) (j:=140) b16660 t16660 rfl
private theorem t16800 : rangeCheck (singleton) 16800 140 = true := by decide +kernel
private theorem b16940 : rangeCheck (singleton) 0 16940 = true := more (i:=16800) (j:=140) b16800 t16800 rfl
private theorem t16940 : rangeCheck (singleton) 16940 140 = true := by decide +kernel
private theorem b17080 : rangeCheck (singleton) 0 17080 = true := more (i:=16940) (j:=140) b16940 t16940 rfl
private theorem t17080 : rangeCheck (singleton) 17080 140 = true := by decide +kernel
private theorem b17220 : rangeCheck (singleton) 0 17220 = true := more (i:=17080) (j:=140) b17080 t17080 rfl
private theorem t17220 : rangeCheck (singleton) 17220 140 = true := by decide +kernel
private theorem b17360 : rangeCheck (singleton) 0 17360 = true := more (i:=17220) (j:=140) b17220 t17220 rfl
private theorem t17360 : rangeCheck (singleton) 17360 140 = true := by decide +kernel
private theorem b17500 : rangeCheck (singleton) 0 17500 = true := more (i:=17360) (j:=140) b17360 t17360 rfl
private theorem t17500 : rangeCheck (singleton) 17500 140 = true := by decide +kernel
private theorem b17640 : rangeCheck (singleton) 0 17640 = true := more (i:=17500) (j:=140) b17500 t17500 rfl
private theorem t17640 : rangeCheck (singleton) 17640 140 = true := by decide +kernel
private theorem b17780 : rangeCheck (singleton) 0 17780 = true := more (i:=17640) (j:=140) b17640 t17640 rfl
private theorem t17780 : rangeCheck (singleton) 17780 140 = true := by decide +kernel
private theorem b17920 : rangeCheck (singleton) 0 17920 = true := more (i:=17780) (j:=140) b17780 t17780 rfl
private theorem t17920 : rangeCheck (singleton) 17920 140 = true := by decide +kernel
private theorem b18060 : rangeCheck (singleton) 0 18060 = true := more (i:=17920) (j:=140) b17920 t17920 rfl
private theorem t18060 : rangeCheck (singleton) 18060 140 = true := by decide +kernel
private theorem b18200 : rangeCheck (singleton) 0 18200 = true := more (i:=18060) (j:=140) b18060 t18060 rfl
private theorem t18200 : rangeCheck (singleton) 18200 140 = true := by decide +kernel
private theorem b18340 : rangeCheck (singleton) 0 18340 = true := more (i:=18200) (j:=140) b18200 t18200 rfl
private theorem t18340 : rangeCheck (singleton) 18340 140 = true := by decide +kernel
private theorem b18480 : rangeCheck (singleton) 0 18480 = true := more (i:=18340) (j:=140) b18340 t18340 rfl
private theorem t18480 : rangeCheck (singleton) 18480 140 = true := by decide +kernel
private theorem b18620 : rangeCheck (singleton) 0 18620 = true := more (i:=18480) (j:=140) b18480 t18480 rfl
private theorem t18620 : rangeCheck (singleton) 18620 140 = true := by decide +kernel
private theorem b18760 : rangeCheck (singleton) 0 18760 = true := more (i:=18620) (j:=140) b18620 t18620 rfl
private theorem t18760 : rangeCheck (singleton) 18760 140 = true := by decide +kernel
private theorem b18900 : rangeCheck (singleton) 0 18900 = true := more (i:=18760) (j:=140) b18760 t18760 rfl
private theorem t18900 : rangeCheck (singleton) 18900 140 = true := by decide +kernel
private theorem b19040 : rangeCheck (singleton) 0 19040 = true := more (i:=18900) (j:=140) b18900 t18900 rfl
private theorem t19040 : rangeCheck (singleton) 19040 140 = true := by decide +kernel
private theorem b19180 : rangeCheck (singleton) 0 19180 = true := more (i:=19040) (j:=140) b19040 t19040 rfl
private theorem t19180 : rangeCheck (singleton) 19180 140 = true := by decide +kernel
private theorem b19320 : rangeCheck (singleton) 0 19320 = true := more (i:=19180) (j:=140) b19180 t19180 rfl
private theorem t19320 : rangeCheck (singleton) 19320 140 = true := by decide +kernel
private theorem b19460 : rangeCheck (singleton) 0 19460 = true := more (i:=19320) (j:=140) b19320 t19320 rfl
private theorem t19460 : rangeCheck (singleton) 19460 140 = true := by decide +kernel
private theorem b19600 : rangeCheck (singleton) 0 19600 = true := more (i:=19460) (j:=140) b19460 t19460 rfl
private theorem t19600 : rangeCheck (singleton) 19600 140 = true := by decide +kernel
private theorem b19740 : rangeCheck (singleton) 0 19740 = true := more (i:=19600) (j:=140) b19600 t19600 rfl
private theorem t19740 : rangeCheck (singleton) 19740 140 = true := by decide +kernel
private theorem b19880 : rangeCheck (singleton) 0 19880 = true := more (i:=19740) (j:=140) b19740 t19740 rfl
private theorem t19880 : rangeCheck (singleton) 19880 140 = true := by decide +kernel
private theorem b20020 : rangeCheck (singleton) 0 20020 = true := more (i:=19880) (j:=140) b19880 t19880 rfl
private theorem t20020 : rangeCheck (singleton) 20020 140 = true := by decide +kernel
private theorem b20160 : rangeCheck (singleton) 0 20160 = true := more (i:=20020) (j:=140) b20020 t20020 rfl
private theorem t20160 : rangeCheck (singleton) 20160 140 = true := by decide +kernel
private theorem b20300 : rangeCheck (singleton) 0 20300 = true := more (i:=20160) (j:=140) b20160 t20160 rfl
private theorem t20300 : rangeCheck (singleton) 20300 140 = true := by decide +kernel
private theorem b20440 : rangeCheck (singleton) 0 20440 = true := more (i:=20300) (j:=140) b20300 t20300 rfl
private theorem t20440 : rangeCheck (singleton) 20440 140 = true := by decide +kernel
private theorem b20580 : rangeCheck (singleton) 0 20580 = true := more (i:=20440) (j:=140) b20440 t20440 rfl
private theorem t20580 : rangeCheck (singleton) 20580 140 = true := by decide +kernel
private theorem b20720 : rangeCheck (singleton) 0 20720 = true := more (i:=20580) (j:=140) b20580 t20580 rfl
private theorem t20720 : rangeCheck (singleton) 20720 140 = true := by decide +kernel
private theorem b20860 : rangeCheck (singleton) 0 20860 = true := more (i:=20720) (j:=140) b20720 t20720 rfl
private theorem t20860 : rangeCheck (singleton) 20860 140 = true := by decide +kernel
private theorem b21000 : rangeCheck (singleton) 0 21000 = true := more (i:=20860) (j:=140) b20860 t20860 rfl
private theorem t21000 : rangeCheck (singleton) 21000 140 = true := by decide +kernel
private theorem b21140 : rangeCheck (singleton) 0 21140 = true := more (i:=21000) (j:=140) b21000 t21000 rfl
private theorem t21140 : rangeCheck (singleton) 21140 140 = true := by decide +kernel
private theorem b21280 : rangeCheck (singleton) 0 21280 = true := more (i:=21140) (j:=140) b21140 t21140 rfl
private theorem t21280 : rangeCheck (singleton) 21280 140 = true := by decide +kernel
private theorem b21420 : rangeCheck (singleton) 0 21420 = true := more (i:=21280) (j:=140) b21280 t21280 rfl
private theorem t21420 : rangeCheck (singleton) 21420 140 = true := by decide +kernel
private theorem b21560 : rangeCheck (singleton) 0 21560 = true := more (i:=21420) (j:=140) b21420 t21420 rfl
private theorem t21560 : rangeCheck (singleton) 21560 140 = true := by decide +kernel
private theorem b21700 : rangeCheck (singleton) 0 21700 = true := more (i:=21560) (j:=140) b21560 t21560 rfl
private theorem t21700 : rangeCheck (singleton) 21700 140 = true := by decide +kernel
private theorem b21840 : rangeCheck (singleton) 0 21840 = true := more (i:=21700) (j:=140) b21700 t21700 rfl
private theorem t21840 : rangeCheck (singleton) 21840 140 = true := by decide +kernel
private theorem b21980 : rangeCheck (singleton) 0 21980 = true := more (i:=21840) (j:=140) b21840 t21840 rfl
private theorem t21980 : rangeCheck (singleton) 21980 140 = true := by decide +kernel
private theorem b22120 : rangeCheck (singleton) 0 22120 = true := more (i:=21980) (j:=140) b21980 t21980 rfl
private theorem t22120 : rangeCheck (singleton) 22120 140 = true := by decide +kernel
private theorem b22260 : rangeCheck (singleton) 0 22260 = true := more (i:=22120) (j:=140) b22120 t22120 rfl
private theorem t22260 : rangeCheck (singleton) 22260 140 = true := by decide +kernel
private theorem b22400 : rangeCheck (singleton) 0 22400 = true := more (i:=22260) (j:=140) b22260 t22260 rfl
private theorem t22400 : rangeCheck (singleton) 22400 140 = true := by decide +kernel
private theorem b22540 : rangeCheck (singleton) 0 22540 = true := more (i:=22400) (j:=140) b22400 t22400 rfl
private theorem t22540 : rangeCheck (singleton) 22540 140 = true := by decide +kernel
private theorem b22680 : rangeCheck (singleton) 0 22680 = true := more (i:=22540) (j:=140) b22540 t22540 rfl
private theorem t22680 : rangeCheck (singleton) 22680 140 = true := by decide +kernel
private theorem b22820 : rangeCheck (singleton) 0 22820 = true := more (i:=22680) (j:=140) b22680 t22680 rfl
private theorem t22820 : rangeCheck (singleton) 22820 140 = true := by decide +kernel
private theorem b22960 : rangeCheck (singleton) 0 22960 = true := more (i:=22820) (j:=140) b22820 t22820 rfl
private theorem t22960 : rangeCheck (singleton) 22960 140 = true := by decide +kernel
private theorem b23100 : rangeCheck (singleton) 0 23100 = true := more (i:=22960) (j:=140) b22960 t22960 rfl
private theorem t23100 : rangeCheck (singleton) 23100 140 = true := by decide +kernel
private theorem b23240 : rangeCheck (singleton) 0 23240 = true := more (i:=23100) (j:=140) b23100 t23100 rfl
private theorem t23240 : rangeCheck (singleton) 23240 140 = true := by decide +kernel
private theorem b23380 : rangeCheck (singleton) 0 23380 = true := more (i:=23240) (j:=140) b23240 t23240 rfl
private theorem t23380 : rangeCheck (singleton) 23380 140 = true := by decide +kernel
private theorem b23520 : rangeCheck (singleton) 0 23520 = true := more (i:=23380) (j:=140) b23380 t23380 rfl
private theorem t23520 : rangeCheck (singleton) 23520 140 = true := by decide +kernel
private theorem b23660 : rangeCheck (singleton) 0 23660 = true := more (i:=23520) (j:=140) b23520 t23520 rfl
private theorem t23660 : rangeCheck (singleton) 23660 140 = true := by decide +kernel
private theorem b23800 : rangeCheck (singleton) 0 23800 = true := more (i:=23660) (j:=140) b23660 t23660 rfl
private theorem t23800 : rangeCheck (singleton) 23800 140 = true := by decide +kernel
private theorem b23940 : rangeCheck (singleton) 0 23940 = true := more (i:=23800) (j:=140) b23800 t23800 rfl
private theorem t23940 : rangeCheck (singleton) 23940 140 = true := by decide +kernel
private theorem b24080 : rangeCheck (singleton) 0 24080 = true := more (i:=23940) (j:=140) b23940 t23940 rfl
private theorem t24080 : rangeCheck (singleton) 24080 140 = true := by decide +kernel
private theorem b24220 : rangeCheck (singleton) 0 24220 = true := more (i:=24080) (j:=140) b24080 t24080 rfl
private theorem t24220 : rangeCheck (singleton) 24220 140 = true := by decide +kernel
private theorem b24360 : rangeCheck (singleton) 0 24360 = true := more (i:=24220) (j:=140) b24220 t24220 rfl
private theorem t24360 : rangeCheck (singleton) 24360 140 = true := by decide +kernel
private theorem b24500 : rangeCheck (singleton) 0 24500 = true := more (i:=24360) (j:=140) b24360 t24360 rfl
private theorem t24500 : rangeCheck (singleton) 24500 140 = true := by decide +kernel
private theorem b24640 : rangeCheck (singleton) 0 24640 = true := more (i:=24500) (j:=140) b24500 t24500 rfl
private theorem t24640 : rangeCheck (singleton) 24640 140 = true := by decide +kernel
private theorem b24780 : rangeCheck (singleton) 0 24780 = true := more (i:=24640) (j:=140) b24640 t24640 rfl
private theorem t24780 : rangeCheck (singleton) 24780 140 = true := by decide +kernel
private theorem b24920 : rangeCheck (singleton) 0 24920 = true := more (i:=24780) (j:=140) b24780 t24780 rfl
private theorem t24920 : rangeCheck (singleton) 24920 140 = true := by decide +kernel
private theorem b25060 : rangeCheck (singleton) 0 25060 = true := more (i:=24920) (j:=140) b24920 t24920 rfl
private theorem t25060 : rangeCheck (singleton) 25060 140 = true := by decide +kernel
private theorem b25200 : rangeCheck (singleton) 0 25200 = true := more (i:=25060) (j:=140) b25060 t25060 rfl
private theorem t25200 : rangeCheck (singleton) 25200 140 = true := by decide +kernel
private theorem b25340 : rangeCheck (singleton) 0 25340 = true := more (i:=25200) (j:=140) b25200 t25200 rfl
private theorem t25340 : rangeCheck (singleton) 25340 140 = true := by decide +kernel
private theorem b25480 : rangeCheck (singleton) 0 25480 = true := more (i:=25340) (j:=140) b25340 t25340 rfl
private theorem t25480 : rangeCheck (singleton) 25480 140 = true := by decide +kernel
private theorem b25620 : rangeCheck (singleton) 0 25620 = true := more (i:=25480) (j:=140) b25480 t25480 rfl
private theorem t25620 : rangeCheck (singleton) 25620 140 = true := by decide +kernel
private theorem b25760 : rangeCheck (singleton) 0 25760 = true := more (i:=25620) (j:=140) b25620 t25620 rfl
private theorem t25760 : rangeCheck (singleton) 25760 140 = true := by decide +kernel
private theorem b25900 : rangeCheck (singleton) 0 25900 = true := more (i:=25760) (j:=140) b25760 t25760 rfl
private theorem t25900 : rangeCheck (singleton) 25900 140 = true := by decide +kernel
private theorem b26040 : rangeCheck (singleton) 0 26040 = true := more (i:=25900) (j:=140) b25900 t25900 rfl
private theorem t26040 : rangeCheck (singleton) 26040 140 = true := by decide +kernel
private theorem b26180 : rangeCheck (singleton) 0 26180 = true := more (i:=26040) (j:=140) b26040 t26040 rfl
private theorem t26180 : rangeCheck (singleton) 26180 140 = true := by decide +kernel
private theorem b26320 : rangeCheck (singleton) 0 26320 = true := more (i:=26180) (j:=140) b26180 t26180 rfl
private theorem t26320 : rangeCheck (singleton) 26320 140 = true := by decide +kernel
private theorem b26460 : rangeCheck (singleton) 0 26460 = true := more (i:=26320) (j:=140) b26320 t26320 rfl
private theorem t26460 : rangeCheck (singleton) 26460 140 = true := by decide +kernel
private theorem b26600 : rangeCheck (singleton) 0 26600 = true := more (i:=26460) (j:=140) b26460 t26460 rfl
private theorem t26600 : rangeCheck (singleton) 26600 140 = true := by decide +kernel
private theorem b26740 : rangeCheck (singleton) 0 26740 = true := more (i:=26600) (j:=140) b26600 t26600 rfl
private theorem t26740 : rangeCheck (singleton) 26740 140 = true := by decide +kernel
private theorem b26880 : rangeCheck (singleton) 0 26880 = true := more (i:=26740) (j:=140) b26740 t26740 rfl
private theorem t26880 : rangeCheck (singleton) 26880 140 = true := by decide +kernel
private theorem b27020 : rangeCheck (singleton) 0 27020 = true := more (i:=26880) (j:=140) b26880 t26880 rfl
private theorem t27020 : rangeCheck (singleton) 27020 140 = true := by decide +kernel
private theorem b27160 : rangeCheck (singleton) 0 27160 = true := more (i:=27020) (j:=140) b27020 t27020 rfl
private theorem t27160 : rangeCheck (singleton) 27160 140 = true := by decide +kernel
private theorem b27300 : rangeCheck (singleton) 0 27300 = true := more (i:=27160) (j:=140) b27160 t27160 rfl
private theorem t27300 : rangeCheck (singleton) 27300 140 = true := by decide +kernel
private theorem b27440 : rangeCheck (singleton) 0 27440 = true := more (i:=27300) (j:=140) b27300 t27300 rfl
private theorem t27440 : rangeCheck (singleton) 27440 140 = true := by decide +kernel
private theorem b27580 : rangeCheck (singleton) 0 27580 = true := more (i:=27440) (j:=140) b27440 t27440 rfl
private theorem t27580 : rangeCheck (singleton) 27580 140 = true := by decide +kernel
private theorem b27720 : rangeCheck (singleton) 0 27720 = true := more (i:=27580) (j:=140) b27580 t27580 rfl
private theorem t27720 : rangeCheck (singleton) 27720 140 = true := by decide +kernel
private theorem b27860 : rangeCheck (singleton) 0 27860 = true := more (i:=27720) (j:=140) b27720 t27720 rfl
private theorem t27860 : rangeCheck (singleton) 27860 140 = true := by decide +kernel
private theorem b28000 : rangeCheck (singleton) 0 28000 = true := more (i:=27860) (j:=140) b27860 t27860 rfl
private theorem t28000 : rangeCheck (singleton) 28000 140 = true := by decide +kernel
private theorem b28140 : rangeCheck (singleton) 0 28140 = true := more (i:=28000) (j:=140) b28000 t28000 rfl
private theorem t28140 : rangeCheck (singleton) 28140 140 = true := by decide +kernel
private theorem b28280 : rangeCheck (singleton) 0 28280 = true := more (i:=28140) (j:=140) b28140 t28140 rfl
private theorem t28280 : rangeCheck (singleton) 28280 140 = true := by decide +kernel
private theorem b28420 : rangeCheck (singleton) 0 28420 = true := more (i:=28280) (j:=140) b28280 t28280 rfl
private theorem t28420 : rangeCheck (singleton) 28420 140 = true := by decide +kernel
private theorem b28560 : rangeCheck (singleton) 0 28560 = true := more (i:=28420) (j:=140) b28420 t28420 rfl
private theorem t28560 : rangeCheck (singleton) 28560 140 = true := by decide +kernel
private theorem b28700 : rangeCheck (singleton) 0 28700 = true := more (i:=28560) (j:=140) b28560 t28560 rfl
private theorem t28700 : rangeCheck (singleton) 28700 140 = true := by decide +kernel
private theorem b28840 : rangeCheck (singleton) 0 28840 = true := more (i:=28700) (j:=140) b28700 t28700 rfl
private theorem t28840 : rangeCheck (singleton) 28840 140 = true := by decide +kernel
private theorem b28980 : rangeCheck (singleton) 0 28980 = true := more (i:=28840) (j:=140) b28840 t28840 rfl
private theorem t28980 : rangeCheck (singleton) 28980 140 = true := by decide +kernel
private theorem b29120 : rangeCheck (singleton) 0 29120 = true := more (i:=28980) (j:=140) b28980 t28980 rfl
private theorem t29120 : rangeCheck (singleton) 29120 140 = true := by decide +kernel
private theorem b29260 : rangeCheck (singleton) 0 29260 = true := more (i:=29120) (j:=140) b29120 t29120 rfl
private theorem t29260 : rangeCheck (singleton) 29260 140 = true := by decide +kernel
private theorem b29400 : rangeCheck (singleton) 0 29400 = true := more (i:=29260) (j:=140) b29260 t29260 rfl
private theorem t29400 : rangeCheck (singleton) 29400 140 = true := by decide +kernel
private theorem b29540 : rangeCheck (singleton) 0 29540 = true := more (i:=29400) (j:=140) b29400 t29400 rfl
private theorem t29540 : rangeCheck (singleton) 29540 140 = true := by decide +kernel
private theorem b29680 : rangeCheck (singleton) 0 29680 = true := more (i:=29540) (j:=140) b29540 t29540 rfl
private theorem t29680 : rangeCheck (singleton) 29680 140 = true := by decide +kernel
private theorem b29820 : rangeCheck (singleton) 0 29820 = true := more (i:=29680) (j:=140) b29680 t29680 rfl
private theorem t29820 : rangeCheck (singleton) 29820 140 = true := by decide +kernel
private theorem b29960 : rangeCheck (singleton) 0 29960 = true := more (i:=29820) (j:=140) b29820 t29820 rfl
private theorem t29960 : rangeCheck (singleton) 29960 140 = true := by decide +kernel
private theorem b30100 : rangeCheck (singleton) 0 30100 = true := more (i:=29960) (j:=140) b29960 t29960 rfl
private theorem t30100 : rangeCheck (singleton) 30100 140 = true := by decide +kernel
private theorem b30240 : rangeCheck (singleton) 0 30240 = true := more (i:=30100) (j:=140) b30100 t30100 rfl
private theorem t30240 : rangeCheck (singleton) 30240 140 = true := by decide +kernel
private theorem b30380 : rangeCheck (singleton) 0 30380 = true := more (i:=30240) (j:=140) b30240 t30240 rfl
private theorem t30380 : rangeCheck (singleton) 30380 140 = true := by decide +kernel
private theorem b30520 : rangeCheck (singleton) 0 30520 = true := more (i:=30380) (j:=140) b30380 t30380 rfl
private theorem t30520 : rangeCheck (singleton) 30520 140 = true := by decide +kernel
private theorem b30660 : rangeCheck (singleton) 0 30660 = true := more (i:=30520) (j:=140) b30520 t30520 rfl
private theorem t30660 : rangeCheck (singleton) 30660 140 = true := by decide +kernel
private theorem b30800 : rangeCheck (singleton) 0 30800 = true := more (i:=30660) (j:=140) b30660 t30660 rfl
private theorem t30800 : rangeCheck (singleton) 30800 140 = true := by decide +kernel
private theorem b30940 : rangeCheck (singleton) 0 30940 = true := more (i:=30800) (j:=140) b30800 t30800 rfl
private theorem t30940 : rangeCheck (singleton) 30940 140 = true := by decide +kernel
private theorem b31080 : rangeCheck (singleton) 0 31080 = true := more (i:=30940) (j:=140) b30940 t30940 rfl
private theorem t31080 : rangeCheck (singleton) 31080 140 = true := by decide +kernel
private theorem b31220 : rangeCheck (singleton) 0 31220 = true := more (i:=31080) (j:=140) b31080 t31080 rfl
private theorem t31220 : rangeCheck (singleton) 31220 140 = true := by decide +kernel
private theorem b31360 : rangeCheck (singleton) 0 31360 = true := more (i:=31220) (j:=140) b31220 t31220 rfl
private theorem t31360 : rangeCheck (singleton) 31360 140 = true := by decide +kernel
private theorem b31500 : rangeCheck (singleton) 0 31500 = true := more (i:=31360) (j:=140) b31360 t31360 rfl
private theorem t31500 : rangeCheck (singleton) 31500 140 = true := by decide +kernel
private theorem b31640 : rangeCheck (singleton) 0 31640 = true := more (i:=31500) (j:=140) b31500 t31500 rfl
private theorem t31640 : rangeCheck (singleton) 31640 140 = true := by decide +kernel
private theorem b31780 : rangeCheck (singleton) 0 31780 = true := more (i:=31640) (j:=140) b31640 t31640 rfl
private theorem t31780 : rangeCheck (singleton) 31780 140 = true := by decide +kernel
private theorem b31920 : rangeCheck (singleton) 0 31920 = true := more (i:=31780) (j:=140) b31780 t31780 rfl
private theorem t31920 : rangeCheck (singleton) 31920 140 = true := by decide +kernel
private theorem b32060 : rangeCheck (singleton) 0 32060 = true := more (i:=31920) (j:=140) b31920 t31920 rfl
private theorem t32060 : rangeCheck (singleton) 32060 140 = true := by decide +kernel
private theorem b32200 : rangeCheck (singleton) 0 32200 = true := more (i:=32060) (j:=140) b32060 t32060 rfl
private theorem t32200 : rangeCheck (singleton) 32200 140 = true := by decide +kernel
private theorem b32340 : rangeCheck (singleton) 0 32340 = true := more (i:=32200) (j:=140) b32200 t32200 rfl
private theorem t32340 : rangeCheck (singleton) 32340 140 = true := by decide +kernel
private theorem b32480 : rangeCheck (singleton) 0 32480 = true := more (i:=32340) (j:=140) b32340 t32340 rfl
private theorem t32480 : rangeCheck (singleton) 32480 140 = true := by decide +kernel
private theorem b32620 : rangeCheck (singleton) 0 32620 = true := more (i:=32480) (j:=140) b32480 t32480 rfl
private theorem t32620 : rangeCheck (singleton) 32620 140 = true := by decide +kernel
private theorem b32760 : rangeCheck (singleton) 0 32760 = true := more (i:=32620) (j:=140) b32620 t32620 rfl
private theorem t32760 : rangeCheck (singleton) 32760 140 = true := by decide +kernel
private theorem b32900 : rangeCheck (singleton) 0 32900 = true := more (i:=32760) (j:=140) b32760 t32760 rfl
private theorem t32900 : rangeCheck (singleton) 32900 140 = true := by decide +kernel
private theorem b33040 : rangeCheck (singleton) 0 33040 = true := more (i:=32900) (j:=140) b32900 t32900 rfl
private theorem t33040 : rangeCheck (singleton) 33040 140 = true := by decide +kernel
private theorem b33180 : rangeCheck (singleton) 0 33180 = true := more (i:=33040) (j:=140) b33040 t33040 rfl
private theorem t33180 : rangeCheck (singleton) 33180 140 = true := by decide +kernel
private theorem b33320 : rangeCheck (singleton) 0 33320 = true := more (i:=33180) (j:=140) b33180 t33180 rfl
private theorem t33320 : rangeCheck (singleton) 33320 140 = true := by decide +kernel
private theorem b33460 : rangeCheck (singleton) 0 33460 = true := more (i:=33320) (j:=140) b33320 t33320 rfl
private theorem t33460 : rangeCheck (singleton) 33460 140 = true := by decide +kernel
private theorem b33600 : rangeCheck (singleton) 0 33600 = true := more (i:=33460) (j:=140) b33460 t33460 rfl
private theorem t33600 : rangeCheck (singleton) 33600 140 = true := by decide +kernel
private theorem b33740 : rangeCheck (singleton) 0 33740 = true := more (i:=33600) (j:=140) b33600 t33600 rfl
private theorem t33740 : rangeCheck (singleton) 33740 140 = true := by decide +kernel
private theorem b33880 : rangeCheck (singleton) 0 33880 = true := more (i:=33740) (j:=140) b33740 t33740 rfl
private theorem t33880 : rangeCheck (singleton) 33880 140 = true := by decide +kernel
private theorem b34020 : rangeCheck (singleton) 0 34020 = true := more (i:=33880) (j:=140) b33880 t33880 rfl
private theorem t34020 : rangeCheck (singleton) 34020 140 = true := by decide +kernel
private theorem b34160 : rangeCheck (singleton) 0 34160 = true := more (i:=34020) (j:=140) b34020 t34020 rfl
private theorem t34160 : rangeCheck (singleton) 34160 140 = true := by decide +kernel
private theorem b34300 : rangeCheck (singleton) 0 34300 = true := more (i:=34160) (j:=140) b34160 t34160 rfl
private theorem t34300 : rangeCheck (singleton) 34300 140 = true := by decide +kernel
private theorem b34440 : rangeCheck (singleton) 0 34440 = true := more (i:=34300) (j:=140) b34300 t34300 rfl
private theorem t34440 : rangeCheck (singleton) 34440 140 = true := by decide +kernel
private theorem b34580 : rangeCheck (singleton) 0 34580 = true := more (i:=34440) (j:=140) b34440 t34440 rfl
private theorem t34580 : rangeCheck (singleton) 34580 140 = true := by decide +kernel
private theorem b34720 : rangeCheck (singleton) 0 34720 = true := more (i:=34580) (j:=140) b34580 t34580 rfl
private theorem t34720 : rangeCheck (singleton) 34720 140 = true := by decide +kernel
private theorem b34860 : rangeCheck (singleton) 0 34860 = true := more (i:=34720) (j:=140) b34720 t34720 rfl
private theorem t34860 : rangeCheck (singleton) 34860 140 = true := by decide +kernel
private theorem b35000 : rangeCheck (singleton) 0 35000 = true := more (i:=34860) (j:=140) b34860 t34860 rfl
private theorem t35000 : rangeCheck (singleton) 35000 140 = true := by decide +kernel
private theorem b35140 : rangeCheck (singleton) 0 35140 = true := more (i:=35000) (j:=140) b35000 t35000 rfl
private theorem t35140 : rangeCheck (singleton) 35140 140 = true := by decide +kernel
private theorem b35280 : rangeCheck (singleton) 0 35280 = true := more (i:=35140) (j:=140) b35140 t35140 rfl
private theorem t35280 : rangeCheck (singleton) 35280 140 = true := by decide +kernel
private theorem b35420 : rangeCheck (singleton) 0 35420 = true := more (i:=35280) (j:=140) b35280 t35280 rfl
private theorem t35420 : rangeCheck (singleton) 35420 140 = true := by decide +kernel
private theorem b35560 : rangeCheck (singleton) 0 35560 = true := more (i:=35420) (j:=140) b35420 t35420 rfl
private theorem t35560 : rangeCheck (singleton) 35560 140 = true := by decide +kernel
private theorem b35700 : rangeCheck (singleton) 0 35700 = true := more (i:=35560) (j:=140) b35560 t35560 rfl
private theorem t35700 : rangeCheck (singleton) 35700 140 = true := by decide +kernel
private theorem b35840 : rangeCheck (singleton) 0 35840 = true := more (i:=35700) (j:=140) b35700 t35700 rfl
private theorem t35840 : rangeCheck (singleton) 35840 140 = true := by decide +kernel
private theorem b35980 : rangeCheck (singleton) 0 35980 = true := more (i:=35840) (j:=140) b35840 t35840 rfl
private theorem t35980 : rangeCheck (singleton) 35980 140 = true := by decide +kernel
private theorem b36120 : rangeCheck (singleton) 0 36120 = true := more (i:=35980) (j:=140) b35980 t35980 rfl
private theorem t36120 : rangeCheck (singleton) 36120 140 = true := by decide +kernel
private theorem b36260 : rangeCheck (singleton) 0 36260 = true := more (i:=36120) (j:=140) b36120 t36120 rfl
private theorem t36260 : rangeCheck (singleton) 36260 140 = true := by decide +kernel
private theorem b36400 : rangeCheck (singleton) 0 36400 = true := more (i:=36260) (j:=140) b36260 t36260 rfl
private theorem t36400 : rangeCheck (singleton) 36400 140 = true := by decide +kernel
private theorem b36540 : rangeCheck (singleton) 0 36540 = true := more (i:=36400) (j:=140) b36400 t36400 rfl
private theorem t36540 : rangeCheck (singleton) 36540 140 = true := by decide +kernel
private theorem b36680 : rangeCheck (singleton) 0 36680 = true := more (i:=36540) (j:=140) b36540 t36540 rfl
private theorem t36680 : rangeCheck (singleton) 36680 140 = true := by decide +kernel
private theorem b36820 : rangeCheck (singleton) 0 36820 = true := more (i:=36680) (j:=140) b36680 t36680 rfl
private theorem t36820 : rangeCheck (singleton) 36820 140 = true := by decide +kernel
private theorem b36960 : rangeCheck (singleton) 0 36960 = true := more (i:=36820) (j:=140) b36820 t36820 rfl
private theorem t36960 : rangeCheck (singleton) 36960 140 = true := by decide +kernel
private theorem b37100 : rangeCheck (singleton) 0 37100 = true := more (i:=36960) (j:=140) b36960 t36960 rfl
private theorem t37100 : rangeCheck (singleton) 37100 140 = true := by decide +kernel
private theorem b37240 : rangeCheck (singleton) 0 37240 = true := more (i:=37100) (j:=140) b37100 t37100 rfl
private theorem t37240 : rangeCheck (singleton) 37240 140 = true := by decide +kernel
private theorem b37380 : rangeCheck (singleton) 0 37380 = true := more (i:=37240) (j:=140) b37240 t37240 rfl
private theorem t37380 : rangeCheck (singleton) 37380 140 = true := by decide +kernel
private theorem b37520 : rangeCheck (singleton) 0 37520 = true := more (i:=37380) (j:=140) b37380 t37380 rfl
private theorem t37520 : rangeCheck (singleton) 37520 140 = true := by decide +kernel
private theorem b37660 : rangeCheck (singleton) 0 37660 = true := more (i:=37520) (j:=140) b37520 t37520 rfl
private theorem t37660 : rangeCheck (singleton) 37660 140 = true := by decide +kernel
private theorem b37800 : rangeCheck (singleton) 0 37800 = true := more (i:=37660) (j:=140) b37660 t37660 rfl
private theorem t37800 : rangeCheck (singleton) 37800 140 = true := by decide +kernel
private theorem b37940 : rangeCheck (singleton) 0 37940 = true := more (i:=37800) (j:=140) b37800 t37800 rfl
private theorem t37940 : rangeCheck (singleton) 37940 140 = true := by decide +kernel
private theorem b38080 : rangeCheck (singleton) 0 38080 = true := more (i:=37940) (j:=140) b37940 t37940 rfl
private theorem t38080 : rangeCheck (singleton) 38080 140 = true := by decide +kernel
private theorem b38220 : rangeCheck (singleton) 0 38220 = true := more (i:=38080) (j:=140) b38080 t38080 rfl
private theorem t38220 : rangeCheck (singleton) 38220 140 = true := by decide +kernel
private theorem b38360 : rangeCheck (singleton) 0 38360 = true := more (i:=38220) (j:=140) b38220 t38220 rfl
private theorem t38360 : rangeCheck (singleton) 38360 140 = true := by decide +kernel
private theorem b38500 : rangeCheck (singleton) 0 38500 = true := more (i:=38360) (j:=140) b38360 t38360 rfl
private theorem t38500 : rangeCheck (singleton) 38500 140 = true := by decide +kernel
private theorem b38640 : rangeCheck (singleton) 0 38640 = true := more (i:=38500) (j:=140) b38500 t38500 rfl
private theorem t38640 : rangeCheck (singleton) 38640 140 = true := by decide +kernel
private theorem b38780 : rangeCheck (singleton) 0 38780 = true := more (i:=38640) (j:=140) b38640 t38640 rfl
private theorem t38780 : rangeCheck (singleton) 38780 140 = true := by decide +kernel
private theorem b38920 : rangeCheck (singleton) 0 38920 = true := more (i:=38780) (j:=140) b38780 t38780 rfl
private theorem t38920 : rangeCheck (singleton) 38920 140 = true := by decide +kernel
private theorem b39060 : rangeCheck (singleton) 0 39060 = true := more (i:=38920) (j:=140) b38920 t38920 rfl
private theorem t39060 : rangeCheck (singleton) 39060 140 = true := by decide +kernel
private theorem b39200 : rangeCheck (singleton) 0 39200 = true := more (i:=39060) (j:=140) b39060 t39060 rfl
private theorem t39200 : rangeCheck (singleton) 39200 140 = true := by decide +kernel
private theorem b39340 : rangeCheck (singleton) 0 39340 = true := more (i:=39200) (j:=140) b39200 t39200 rfl
private theorem t39340 : rangeCheck (singleton) 39340 140 = true := by decide +kernel
private theorem b39480 : rangeCheck (singleton) 0 39480 = true := more (i:=39340) (j:=140) b39340 t39340 rfl
private theorem t39480 : rangeCheck (singleton) 39480 140 = true := by decide +kernel
private theorem b39620 : rangeCheck (singleton) 0 39620 = true := more (i:=39480) (j:=140) b39480 t39480 rfl
private theorem t39620 : rangeCheck (singleton) 39620 140 = true := by decide +kernel
private theorem b39760 : rangeCheck (singleton) 0 39760 = true := more (i:=39620) (j:=140) b39620 t39620 rfl
private theorem t39760 : rangeCheck (singleton) 39760 140 = true := by decide +kernel
private theorem b39900 : rangeCheck (singleton) 0 39900 = true := more (i:=39760) (j:=140) b39760 t39760 rfl
private theorem t39900 : rangeCheck (singleton) 39900 140 = true := by decide +kernel
private theorem b40040 : rangeCheck (singleton) 0 40040 = true := more (i:=39900) (j:=140) b39900 t39900 rfl
private theorem t40040 : rangeCheck (singleton) 40040 140 = true := by decide +kernel
private theorem b40180 : rangeCheck (singleton) 0 40180 = true := more (i:=40040) (j:=140) b40040 t40040 rfl
private theorem t40180 : rangeCheck (singleton) 40180 140 = true := by decide +kernel
private theorem b40320 : rangeCheck (singleton) 0 40320 = true := more (i:=40180) (j:=140) b40180 t40180 rfl
private theorem t40320 : rangeCheck (singleton) 40320 140 = true := by decide +kernel
private theorem b40460 : rangeCheck (singleton) 0 40460 = true := more (i:=40320) (j:=140) b40320 t40320 rfl
private theorem t40460 : rangeCheck (singleton) 40460 140 = true := by decide +kernel
private theorem b40600 : rangeCheck (singleton) 0 40600 = true := more (i:=40460) (j:=140) b40460 t40460 rfl
private theorem t40600 : rangeCheck (singleton) 40600 140 = true := by decide +kernel
private theorem b40740 : rangeCheck (singleton) 0 40740 = true := more (i:=40600) (j:=140) b40600 t40600 rfl
private theorem t40740 : rangeCheck (singleton) 40740 140 = true := by decide +kernel
private theorem b40880 : rangeCheck (singleton) 0 40880 = true := more (i:=40740) (j:=140) b40740 t40740 rfl
private theorem t40880 : rangeCheck (singleton) 40880 140 = true := by decide +kernel
private theorem b41020 : rangeCheck (singleton) 0 41020 = true := more (i:=40880) (j:=140) b40880 t40880 rfl
private theorem t41020 : rangeCheck (singleton) 41020 140 = true := by decide +kernel
private theorem b41160 : rangeCheck (singleton) 0 41160 = true := more (i:=41020) (j:=140) b41020 t41020 rfl
private theorem t41160 : rangeCheck (singleton) 41160 140 = true := by decide +kernel
private theorem b41300 : rangeCheck (singleton) 0 41300 = true := more (i:=41160) (j:=140) b41160 t41160 rfl
private theorem t41300 : rangeCheck (singleton) 41300 140 = true := by decide +kernel
private theorem b41440 : rangeCheck (singleton) 0 41440 = true := more (i:=41300) (j:=140) b41300 t41300 rfl
private theorem t41440 : rangeCheck (singleton) 41440 140 = true := by decide +kernel
private theorem b41580 : rangeCheck (singleton) 0 41580 = true := more (i:=41440) (j:=140) b41440 t41440 rfl
private theorem t41580 : rangeCheck (singleton) 41580 140 = true := by decide +kernel
private theorem b41720 : rangeCheck (singleton) 0 41720 = true := more (i:=41580) (j:=140) b41580 t41580 rfl
private theorem t41720 : rangeCheck (singleton) 41720 140 = true := by decide +kernel
private theorem b41860 : rangeCheck (singleton) 0 41860 = true := more (i:=41720) (j:=140) b41720 t41720 rfl
private theorem t41860 : rangeCheck (singleton) 41860 140 = true := by decide +kernel
private theorem b42000 : rangeCheck (singleton) 0 42000 = true := more (i:=41860) (j:=140) b41860 t41860 rfl
private theorem t42000 : rangeCheck (singleton) 42000 140 = true := by decide +kernel
private theorem b42140 : rangeCheck (singleton) 0 42140 = true := more (i:=42000) (j:=140) b42000 t42000 rfl
private theorem t42140 : rangeCheck (singleton) 42140 140 = true := by decide +kernel
private theorem b42280 : rangeCheck (singleton) 0 42280 = true := more (i:=42140) (j:=140) b42140 t42140 rfl
private theorem t42280 : rangeCheck (singleton) 42280 140 = true := by decide +kernel
private theorem b42420 : rangeCheck (singleton) 0 42420 = true := more (i:=42280) (j:=140) b42280 t42280 rfl
private theorem t42420 : rangeCheck (singleton) 42420 140 = true := by decide +kernel
private theorem b42560 : rangeCheck (singleton) 0 42560 = true := more (i:=42420) (j:=140) b42420 t42420 rfl
private theorem t42560 : rangeCheck (singleton) 42560 140 = true := by decide +kernel
private theorem b42700 : rangeCheck (singleton) 0 42700 = true := more (i:=42560) (j:=140) b42560 t42560 rfl
private theorem t42700 : rangeCheck (singleton) 42700 140 = true := by decide +kernel
private theorem b42840 : rangeCheck (singleton) 0 42840 = true := more (i:=42700) (j:=140) b42700 t42700 rfl
private theorem t42840 : rangeCheck (singleton) 42840 140 = true := by decide +kernel
private theorem b42980 : rangeCheck (singleton) 0 42980 = true := more (i:=42840) (j:=140) b42840 t42840 rfl
private theorem t42980 : rangeCheck (singleton) 42980 140 = true := by decide +kernel
private theorem b43120 : rangeCheck (singleton) 0 43120 = true := more (i:=42980) (j:=140) b42980 t42980 rfl
private theorem t43120 : rangeCheck (singleton) 43120 140 = true := by decide +kernel
private theorem b43260 : rangeCheck (singleton) 0 43260 = true := more (i:=43120) (j:=140) b43120 t43120 rfl
private theorem t43260 : rangeCheck (singleton) 43260 140 = true := by decide +kernel
private theorem b43400 : rangeCheck (singleton) 0 43400 = true := more (i:=43260) (j:=140) b43260 t43260 rfl
private theorem t43400 : rangeCheck (singleton) 43400 140 = true := by decide +kernel
private theorem b43540 : rangeCheck (singleton) 0 43540 = true := more (i:=43400) (j:=140) b43400 t43400 rfl
private theorem t43540 : rangeCheck (singleton) 43540 140 = true := by decide +kernel
private theorem b43680 : rangeCheck (singleton) 0 43680 = true := more (i:=43540) (j:=140) b43540 t43540 rfl
private theorem t43680 : rangeCheck (singleton) 43680 140 = true := by decide +kernel
private theorem b43820 : rangeCheck (singleton) 0 43820 = true := more (i:=43680) (j:=140) b43680 t43680 rfl
private theorem t43820 : rangeCheck (singleton) 43820 140 = true := by decide +kernel
private theorem b43960 : rangeCheck (singleton) 0 43960 = true := more (i:=43820) (j:=140) b43820 t43820 rfl
private theorem t43960 : rangeCheck (singleton) 43960 140 = true := by decide +kernel
private theorem b44100 : rangeCheck (singleton) 0 44100 = true := more (i:=43960) (j:=140) b43960 t43960 rfl
private theorem t44100 : rangeCheck (singleton) 44100 140 = true := by decide +kernel
private theorem b44240 : rangeCheck (singleton) 0 44240 = true := more (i:=44100) (j:=140) b44100 t44100 rfl
private theorem t44240 : rangeCheck (singleton) 44240 140 = true := by decide +kernel
private theorem b44380 : rangeCheck (singleton) 0 44380 = true := more (i:=44240) (j:=140) b44240 t44240 rfl
private theorem t44380 : rangeCheck (singleton) 44380 140 = true := by decide +kernel
private theorem b44520 : rangeCheck (singleton) 0 44520 = true := more (i:=44380) (j:=140) b44380 t44380 rfl
private theorem t44520 : rangeCheck (singleton) 44520 140 = true := by decide +kernel
private theorem b44660 : rangeCheck (singleton) 0 44660 = true := more (i:=44520) (j:=140) b44520 t44520 rfl
private theorem t44660 : rangeCheck (singleton) 44660 140 = true := by decide +kernel
private theorem b44800 : rangeCheck (singleton) 0 44800 = true := more (i:=44660) (j:=140) b44660 t44660 rfl
private theorem t44800 : rangeCheck (singleton) 44800 140 = true := by decide +kernel
private theorem b44940 : rangeCheck (singleton) 0 44940 = true := more (i:=44800) (j:=140) b44800 t44800 rfl
private theorem t44940 : rangeCheck (singleton) 44940 140 = true := by decide +kernel
private theorem b45080 : rangeCheck (singleton) 0 45080 = true := more (i:=44940) (j:=140) b44940 t44940 rfl
private theorem t45080 : rangeCheck (singleton) 45080 140 = true := by decide +kernel
private theorem b45220 : rangeCheck (singleton) 0 45220 = true := more (i:=45080) (j:=140) b45080 t45080 rfl
private theorem t45220 : rangeCheck (singleton) 45220 140 = true := by decide +kernel
private theorem b45360 : rangeCheck (singleton) 0 45360 = true := more (i:=45220) (j:=140) b45220 t45220 rfl
private theorem t45360 : rangeCheck (singleton) 45360 140 = true := by decide +kernel
private theorem b45500 : rangeCheck (singleton) 0 45500 = true := more (i:=45360) (j:=140) b45360 t45360 rfl
private theorem t45500 : rangeCheck (singleton) 45500 140 = true := by decide +kernel
private theorem b45640 : rangeCheck (singleton) 0 45640 = true := more (i:=45500) (j:=140) b45500 t45500 rfl
private theorem t45640 : rangeCheck (singleton) 45640 140 = true := by decide +kernel
private theorem b45780 : rangeCheck (singleton) 0 45780 = true := more (i:=45640) (j:=140) b45640 t45640 rfl
private theorem t45780 : rangeCheck (singleton) 45780 140 = true := by decide +kernel
private theorem b45920 : rangeCheck (singleton) 0 45920 = true := more (i:=45780) (j:=140) b45780 t45780 rfl
private theorem t45920 : rangeCheck (singleton) 45920 140 = true := by decide +kernel
private theorem b46060 : rangeCheck (singleton) 0 46060 = true := more (i:=45920) (j:=140) b45920 t45920 rfl
private theorem t46060 : rangeCheck (singleton) 46060 140 = true := by decide +kernel
private theorem b46200 : rangeCheck (singleton) 0 46200 = true := more (i:=46060) (j:=140) b46060 t46060 rfl
private theorem t46200 : rangeCheck (singleton) 46200 140 = true := by decide +kernel
private theorem b46340 : rangeCheck (singleton) 0 46340 = true := more (i:=46200) (j:=140) b46200 t46200 rfl
private theorem t46340 : rangeCheck (singleton) 46340 140 = true := by decide +kernel
private theorem b46480 : rangeCheck (singleton) 0 46480 = true := more (i:=46340) (j:=140) b46340 t46340 rfl
private theorem t46480 : rangeCheck (singleton) 46480 140 = true := by decide +kernel
private theorem b46620 : rangeCheck (singleton) 0 46620 = true := more (i:=46480) (j:=140) b46480 t46480 rfl
private theorem t46620 : rangeCheck (singleton) 46620 140 = true := by decide +kernel
private theorem b46760 : rangeCheck (singleton) 0 46760 = true := more (i:=46620) (j:=140) b46620 t46620 rfl
private theorem t46760 : rangeCheck (singleton) 46760 140 = true := by decide +kernel
private theorem b46900 : rangeCheck (singleton) 0 46900 = true := more (i:=46760) (j:=140) b46760 t46760 rfl
private theorem t46900 : rangeCheck (singleton) 46900 140 = true := by decide +kernel
private theorem b47040 : rangeCheck (singleton) 0 47040 = true := more (i:=46900) (j:=140) b46900 t46900 rfl
private theorem t47040 : rangeCheck (singleton) 47040 140 = true := by decide +kernel
private theorem b47180 : rangeCheck (singleton) 0 47180 = true := more (i:=47040) (j:=140) b47040 t47040 rfl
private theorem t47180 : rangeCheck (singleton) 47180 140 = true := by decide +kernel
private theorem b47320 : rangeCheck (singleton) 0 47320 = true := more (i:=47180) (j:=140) b47180 t47180 rfl
private theorem t47320 : rangeCheck (singleton) 47320 140 = true := by decide +kernel
private theorem b47460 : rangeCheck (singleton) 0 47460 = true := more (i:=47320) (j:=140) b47320 t47320 rfl
private theorem t47460 : rangeCheck (singleton) 47460 140 = true := by decide +kernel
private theorem b47600 : rangeCheck (singleton) 0 47600 = true := more (i:=47460) (j:=140) b47460 t47460 rfl
private theorem t47600 : rangeCheck (singleton) 47600 140 = true := by decide +kernel
private theorem b47740 : rangeCheck (singleton) 0 47740 = true := more (i:=47600) (j:=140) b47600 t47600 rfl
private theorem t47740 : rangeCheck (singleton) 47740 138 = true := by decide +kernel
private theorem b47878 : rangeCheck (singleton) 0 47878 = true := more (i:=47740) (j:=138) b47740 t47740 rfl
theorem Singletons_ok (i : Nat) (hi : i < 47878) : (singleton) i = true :=
  range_ok b47878 i (Nat.zero_le i) (by omega)
#print axioms Singletons_ok
end Forest
