import RegionShape
namespace Forest
set_option maxRecDepth 7000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem t0 : rangeCheck (onLeaf shape) 0 320 = true := by decide +kernel
private theorem b320 : rangeCheck (onLeaf shape) 0 320 = true := more (i:=0) (j:=320) (by rfl) t0 rfl
private theorem t320 : rangeCheck (onLeaf shape) 320 320 = true := by decide +kernel
private theorem b640 : rangeCheck (onLeaf shape) 0 640 = true := more (i:=320) (j:=320) b320 t320 rfl
private theorem t640 : rangeCheck (onLeaf shape) 640 320 = true := by decide +kernel
private theorem b960 : rangeCheck (onLeaf shape) 0 960 = true := more (i:=640) (j:=320) b640 t640 rfl
private theorem t960 : rangeCheck (onLeaf shape) 960 320 = true := by decide +kernel
private theorem b1280 : rangeCheck (onLeaf shape) 0 1280 = true := more (i:=960) (j:=320) b960 t960 rfl
private theorem t1280 : rangeCheck (onLeaf shape) 1280 320 = true := by decide +kernel
private theorem b1600 : rangeCheck (onLeaf shape) 0 1600 = true := more (i:=1280) (j:=320) b1280 t1280 rfl
private theorem t1600 : rangeCheck (onLeaf shape) 1600 320 = true := by decide +kernel
private theorem b1920 : rangeCheck (onLeaf shape) 0 1920 = true := more (i:=1600) (j:=320) b1600 t1600 rfl
private theorem t1920 : rangeCheck (onLeaf shape) 1920 320 = true := by decide +kernel
private theorem b2240 : rangeCheck (onLeaf shape) 0 2240 = true := more (i:=1920) (j:=320) b1920 t1920 rfl
private theorem t2240 : rangeCheck (onLeaf shape) 2240 320 = true := by decide +kernel
private theorem b2560 : rangeCheck (onLeaf shape) 0 2560 = true := more (i:=2240) (j:=320) b2240 t2240 rfl
private theorem t2560 : rangeCheck (onLeaf shape) 2560 320 = true := by decide +kernel
private theorem b2880 : rangeCheck (onLeaf shape) 0 2880 = true := more (i:=2560) (j:=320) b2560 t2560 rfl
private theorem t2880 : rangeCheck (onLeaf shape) 2880 320 = true := by decide +kernel
private theorem b3200 : rangeCheck (onLeaf shape) 0 3200 = true := more (i:=2880) (j:=320) b2880 t2880 rfl
private theorem t3200 : rangeCheck (onLeaf shape) 3200 320 = true := by decide +kernel
private theorem b3520 : rangeCheck (onLeaf shape) 0 3520 = true := more (i:=3200) (j:=320) b3200 t3200 rfl
private theorem t3520 : rangeCheck (onLeaf shape) 3520 320 = true := by decide +kernel
private theorem b3840 : rangeCheck (onLeaf shape) 0 3840 = true := more (i:=3520) (j:=320) b3520 t3520 rfl
private theorem t3840 : rangeCheck (onLeaf shape) 3840 320 = true := by decide +kernel
private theorem b4160 : rangeCheck (onLeaf shape) 0 4160 = true := more (i:=3840) (j:=320) b3840 t3840 rfl
private theorem t4160 : rangeCheck (onLeaf shape) 4160 320 = true := by decide +kernel
private theorem b4480 : rangeCheck (onLeaf shape) 0 4480 = true := more (i:=4160) (j:=320) b4160 t4160 rfl
private theorem t4480 : rangeCheck (onLeaf shape) 4480 320 = true := by decide +kernel
private theorem b4800 : rangeCheck (onLeaf shape) 0 4800 = true := more (i:=4480) (j:=320) b4480 t4480 rfl
private theorem t4800 : rangeCheck (onLeaf shape) 4800 320 = true := by decide +kernel
private theorem b5120 : rangeCheck (onLeaf shape) 0 5120 = true := more (i:=4800) (j:=320) b4800 t4800 rfl
private theorem t5120 : rangeCheck (onLeaf shape) 5120 320 = true := by decide +kernel
private theorem b5440 : rangeCheck (onLeaf shape) 0 5440 = true := more (i:=5120) (j:=320) b5120 t5120 rfl
private theorem t5440 : rangeCheck (onLeaf shape) 5440 320 = true := by decide +kernel
private theorem b5760 : rangeCheck (onLeaf shape) 0 5760 = true := more (i:=5440) (j:=320) b5440 t5440 rfl
private theorem t5760 : rangeCheck (onLeaf shape) 5760 320 = true := by decide +kernel
private theorem b6080 : rangeCheck (onLeaf shape) 0 6080 = true := more (i:=5760) (j:=320) b5760 t5760 rfl
private theorem t6080 : rangeCheck (onLeaf shape) 6080 320 = true := by decide +kernel
private theorem b6400 : rangeCheck (onLeaf shape) 0 6400 = true := more (i:=6080) (j:=320) b6080 t6080 rfl
private theorem t6400 : rangeCheck (onLeaf shape) 6400 320 = true := by decide +kernel
private theorem b6720 : rangeCheck (onLeaf shape) 0 6720 = true := more (i:=6400) (j:=320) b6400 t6400 rfl
private theorem t6720 : rangeCheck (onLeaf shape) 6720 320 = true := by decide +kernel
private theorem b7040 : rangeCheck (onLeaf shape) 0 7040 = true := more (i:=6720) (j:=320) b6720 t6720 rfl
private theorem t7040 : rangeCheck (onLeaf shape) 7040 320 = true := by decide +kernel
private theorem b7360 : rangeCheck (onLeaf shape) 0 7360 = true := more (i:=7040) (j:=320) b7040 t7040 rfl
private theorem t7360 : rangeCheck (onLeaf shape) 7360 320 = true := by decide +kernel
private theorem b7680 : rangeCheck (onLeaf shape) 0 7680 = true := more (i:=7360) (j:=320) b7360 t7360 rfl
private theorem t7680 : rangeCheck (onLeaf shape) 7680 320 = true := by decide +kernel
private theorem b8000 : rangeCheck (onLeaf shape) 0 8000 = true := more (i:=7680) (j:=320) b7680 t7680 rfl
private theorem t8000 : rangeCheck (onLeaf shape) 8000 320 = true := by decide +kernel
private theorem b8320 : rangeCheck (onLeaf shape) 0 8320 = true := more (i:=8000) (j:=320) b8000 t8000 rfl
private theorem t8320 : rangeCheck (onLeaf shape) 8320 320 = true := by decide +kernel
private theorem b8640 : rangeCheck (onLeaf shape) 0 8640 = true := more (i:=8320) (j:=320) b8320 t8320 rfl
private theorem t8640 : rangeCheck (onLeaf shape) 8640 320 = true := by decide +kernel
private theorem b8960 : rangeCheck (onLeaf shape) 0 8960 = true := more (i:=8640) (j:=320) b8640 t8640 rfl
private theorem t8960 : rangeCheck (onLeaf shape) 8960 320 = true := by decide +kernel
private theorem b9280 : rangeCheck (onLeaf shape) 0 9280 = true := more (i:=8960) (j:=320) b8960 t8960 rfl
private theorem t9280 : rangeCheck (onLeaf shape) 9280 320 = true := by decide +kernel
private theorem b9600 : rangeCheck (onLeaf shape) 0 9600 = true := more (i:=9280) (j:=320) b9280 t9280 rfl
private theorem t9600 : rangeCheck (onLeaf shape) 9600 320 = true := by decide +kernel
private theorem b9920 : rangeCheck (onLeaf shape) 0 9920 = true := more (i:=9600) (j:=320) b9600 t9600 rfl
private theorem t9920 : rangeCheck (onLeaf shape) 9920 320 = true := by decide +kernel
private theorem b10240 : rangeCheck (onLeaf shape) 0 10240 = true := more (i:=9920) (j:=320) b9920 t9920 rfl
private theorem t10240 : rangeCheck (onLeaf shape) 10240 320 = true := by decide +kernel
private theorem b10560 : rangeCheck (onLeaf shape) 0 10560 = true := more (i:=10240) (j:=320) b10240 t10240 rfl
private theorem t10560 : rangeCheck (onLeaf shape) 10560 320 = true := by decide +kernel
private theorem b10880 : rangeCheck (onLeaf shape) 0 10880 = true := more (i:=10560) (j:=320) b10560 t10560 rfl
private theorem t10880 : rangeCheck (onLeaf shape) 10880 320 = true := by decide +kernel
private theorem b11200 : rangeCheck (onLeaf shape) 0 11200 = true := more (i:=10880) (j:=320) b10880 t10880 rfl
private theorem t11200 : rangeCheck (onLeaf shape) 11200 320 = true := by decide +kernel
private theorem b11520 : rangeCheck (onLeaf shape) 0 11520 = true := more (i:=11200) (j:=320) b11200 t11200 rfl
private theorem t11520 : rangeCheck (onLeaf shape) 11520 320 = true := by decide +kernel
private theorem b11840 : rangeCheck (onLeaf shape) 0 11840 = true := more (i:=11520) (j:=320) b11520 t11520 rfl
private theorem t11840 : rangeCheck (onLeaf shape) 11840 320 = true := by decide +kernel
private theorem b12160 : rangeCheck (onLeaf shape) 0 12160 = true := more (i:=11840) (j:=320) b11840 t11840 rfl
private theorem t12160 : rangeCheck (onLeaf shape) 12160 320 = true := by decide +kernel
private theorem b12480 : rangeCheck (onLeaf shape) 0 12480 = true := more (i:=12160) (j:=320) b12160 t12160 rfl
private theorem t12480 : rangeCheck (onLeaf shape) 12480 320 = true := by decide +kernel
private theorem b12800 : rangeCheck (onLeaf shape) 0 12800 = true := more (i:=12480) (j:=320) b12480 t12480 rfl
private theorem t12800 : rangeCheck (onLeaf shape) 12800 320 = true := by decide +kernel
private theorem b13120 : rangeCheck (onLeaf shape) 0 13120 = true := more (i:=12800) (j:=320) b12800 t12800 rfl
private theorem t13120 : rangeCheck (onLeaf shape) 13120 320 = true := by decide +kernel
private theorem b13440 : rangeCheck (onLeaf shape) 0 13440 = true := more (i:=13120) (j:=320) b13120 t13120 rfl
private theorem t13440 : rangeCheck (onLeaf shape) 13440 320 = true := by decide +kernel
private theorem b13760 : rangeCheck (onLeaf shape) 0 13760 = true := more (i:=13440) (j:=320) b13440 t13440 rfl
private theorem t13760 : rangeCheck (onLeaf shape) 13760 320 = true := by decide +kernel
private theorem b14080 : rangeCheck (onLeaf shape) 0 14080 = true := more (i:=13760) (j:=320) b13760 t13760 rfl
private theorem t14080 : rangeCheck (onLeaf shape) 14080 320 = true := by decide +kernel
private theorem b14400 : rangeCheck (onLeaf shape) 0 14400 = true := more (i:=14080) (j:=320) b14080 t14080 rfl
private theorem t14400 : rangeCheck (onLeaf shape) 14400 320 = true := by decide +kernel
private theorem b14720 : rangeCheck (onLeaf shape) 0 14720 = true := more (i:=14400) (j:=320) b14400 t14400 rfl
private theorem t14720 : rangeCheck (onLeaf shape) 14720 320 = true := by decide +kernel
private theorem b15040 : rangeCheck (onLeaf shape) 0 15040 = true := more (i:=14720) (j:=320) b14720 t14720 rfl
private theorem t15040 : rangeCheck (onLeaf shape) 15040 320 = true := by decide +kernel
private theorem b15360 : rangeCheck (onLeaf shape) 0 15360 = true := more (i:=15040) (j:=320) b15040 t15040 rfl
private theorem t15360 : rangeCheck (onLeaf shape) 15360 320 = true := by decide +kernel
private theorem b15680 : rangeCheck (onLeaf shape) 0 15680 = true := more (i:=15360) (j:=320) b15360 t15360 rfl
private theorem t15680 : rangeCheck (onLeaf shape) 15680 320 = true := by decide +kernel
private theorem b16000 : rangeCheck (onLeaf shape) 0 16000 = true := more (i:=15680) (j:=320) b15680 t15680 rfl
private theorem t16000 : rangeCheck (onLeaf shape) 16000 320 = true := by decide +kernel
private theorem b16320 : rangeCheck (onLeaf shape) 0 16320 = true := more (i:=16000) (j:=320) b16000 t16000 rfl
private theorem t16320 : rangeCheck (onLeaf shape) 16320 320 = true := by decide +kernel
private theorem b16640 : rangeCheck (onLeaf shape) 0 16640 = true := more (i:=16320) (j:=320) b16320 t16320 rfl
private theorem t16640 : rangeCheck (onLeaf shape) 16640 320 = true := by decide +kernel
private theorem b16960 : rangeCheck (onLeaf shape) 0 16960 = true := more (i:=16640) (j:=320) b16640 t16640 rfl
private theorem t16960 : rangeCheck (onLeaf shape) 16960 320 = true := by decide +kernel
private theorem b17280 : rangeCheck (onLeaf shape) 0 17280 = true := more (i:=16960) (j:=320) b16960 t16960 rfl
private theorem t17280 : rangeCheck (onLeaf shape) 17280 320 = true := by decide +kernel
private theorem b17600 : rangeCheck (onLeaf shape) 0 17600 = true := more (i:=17280) (j:=320) b17280 t17280 rfl
private theorem t17600 : rangeCheck (onLeaf shape) 17600 320 = true := by decide +kernel
private theorem b17920 : rangeCheck (onLeaf shape) 0 17920 = true := more (i:=17600) (j:=320) b17600 t17600 rfl
private theorem t17920 : rangeCheck (onLeaf shape) 17920 320 = true := by decide +kernel
private theorem b18240 : rangeCheck (onLeaf shape) 0 18240 = true := more (i:=17920) (j:=320) b17920 t17920 rfl
private theorem t18240 : rangeCheck (onLeaf shape) 18240 320 = true := by decide +kernel
private theorem b18560 : rangeCheck (onLeaf shape) 0 18560 = true := more (i:=18240) (j:=320) b18240 t18240 rfl
private theorem t18560 : rangeCheck (onLeaf shape) 18560 320 = true := by decide +kernel
private theorem b18880 : rangeCheck (onLeaf shape) 0 18880 = true := more (i:=18560) (j:=320) b18560 t18560 rfl
private theorem t18880 : rangeCheck (onLeaf shape) 18880 320 = true := by decide +kernel
private theorem b19200 : rangeCheck (onLeaf shape) 0 19200 = true := more (i:=18880) (j:=320) b18880 t18880 rfl
private theorem t19200 : rangeCheck (onLeaf shape) 19200 320 = true := by decide +kernel
private theorem b19520 : rangeCheck (onLeaf shape) 0 19520 = true := more (i:=19200) (j:=320) b19200 t19200 rfl
private theorem t19520 : rangeCheck (onLeaf shape) 19520 320 = true := by decide +kernel
private theorem b19840 : rangeCheck (onLeaf shape) 0 19840 = true := more (i:=19520) (j:=320) b19520 t19520 rfl
private theorem t19840 : rangeCheck (onLeaf shape) 19840 320 = true := by decide +kernel
private theorem b20160 : rangeCheck (onLeaf shape) 0 20160 = true := more (i:=19840) (j:=320) b19840 t19840 rfl
private theorem t20160 : rangeCheck (onLeaf shape) 20160 320 = true := by decide +kernel
private theorem b20480 : rangeCheck (onLeaf shape) 0 20480 = true := more (i:=20160) (j:=320) b20160 t20160 rfl
private theorem t20480 : rangeCheck (onLeaf shape) 20480 320 = true := by decide +kernel
private theorem b20800 : rangeCheck (onLeaf shape) 0 20800 = true := more (i:=20480) (j:=320) b20480 t20480 rfl
private theorem t20800 : rangeCheck (onLeaf shape) 20800 320 = true := by decide +kernel
private theorem b21120 : rangeCheck (onLeaf shape) 0 21120 = true := more (i:=20800) (j:=320) b20800 t20800 rfl
private theorem t21120 : rangeCheck (onLeaf shape) 21120 320 = true := by decide +kernel
private theorem b21440 : rangeCheck (onLeaf shape) 0 21440 = true := more (i:=21120) (j:=320) b21120 t21120 rfl
private theorem t21440 : rangeCheck (onLeaf shape) 21440 320 = true := by decide +kernel
private theorem b21760 : rangeCheck (onLeaf shape) 0 21760 = true := more (i:=21440) (j:=320) b21440 t21440 rfl
private theorem t21760 : rangeCheck (onLeaf shape) 21760 320 = true := by decide +kernel
private theorem b22080 : rangeCheck (onLeaf shape) 0 22080 = true := more (i:=21760) (j:=320) b21760 t21760 rfl
private theorem t22080 : rangeCheck (onLeaf shape) 22080 320 = true := by decide +kernel
private theorem b22400 : rangeCheck (onLeaf shape) 0 22400 = true := more (i:=22080) (j:=320) b22080 t22080 rfl
private theorem t22400 : rangeCheck (onLeaf shape) 22400 320 = true := by decide +kernel
private theorem b22720 : rangeCheck (onLeaf shape) 0 22720 = true := more (i:=22400) (j:=320) b22400 t22400 rfl
private theorem t22720 : rangeCheck (onLeaf shape) 22720 320 = true := by decide +kernel
private theorem b23040 : rangeCheck (onLeaf shape) 0 23040 = true := more (i:=22720) (j:=320) b22720 t22720 rfl
private theorem t23040 : rangeCheck (onLeaf shape) 23040 320 = true := by decide +kernel
private theorem b23360 : rangeCheck (onLeaf shape) 0 23360 = true := more (i:=23040) (j:=320) b23040 t23040 rfl
private theorem t23360 : rangeCheck (onLeaf shape) 23360 320 = true := by decide +kernel
private theorem b23680 : rangeCheck (onLeaf shape) 0 23680 = true := more (i:=23360) (j:=320) b23360 t23360 rfl
private theorem t23680 : rangeCheck (onLeaf shape) 23680 320 = true := by decide +kernel
private theorem b24000 : rangeCheck (onLeaf shape) 0 24000 = true := more (i:=23680) (j:=320) b23680 t23680 rfl
private theorem t24000 : rangeCheck (onLeaf shape) 24000 320 = true := by decide +kernel
private theorem b24320 : rangeCheck (onLeaf shape) 0 24320 = true := more (i:=24000) (j:=320) b24000 t24000 rfl
private theorem t24320 : rangeCheck (onLeaf shape) 24320 320 = true := by decide +kernel
private theorem b24640 : rangeCheck (onLeaf shape) 0 24640 = true := more (i:=24320) (j:=320) b24320 t24320 rfl
private theorem t24640 : rangeCheck (onLeaf shape) 24640 320 = true := by decide +kernel
private theorem b24960 : rangeCheck (onLeaf shape) 0 24960 = true := more (i:=24640) (j:=320) b24640 t24640 rfl
private theorem t24960 : rangeCheck (onLeaf shape) 24960 320 = true := by decide +kernel
private theorem b25280 : rangeCheck (onLeaf shape) 0 25280 = true := more (i:=24960) (j:=320) b24960 t24960 rfl
private theorem t25280 : rangeCheck (onLeaf shape) 25280 320 = true := by decide +kernel
private theorem b25600 : rangeCheck (onLeaf shape) 0 25600 = true := more (i:=25280) (j:=320) b25280 t25280 rfl
private theorem t25600 : rangeCheck (onLeaf shape) 25600 320 = true := by decide +kernel
private theorem b25920 : rangeCheck (onLeaf shape) 0 25920 = true := more (i:=25600) (j:=320) b25600 t25600 rfl
private theorem t25920 : rangeCheck (onLeaf shape) 25920 320 = true := by decide +kernel
private theorem b26240 : rangeCheck (onLeaf shape) 0 26240 = true := more (i:=25920) (j:=320) b25920 t25920 rfl
private theorem t26240 : rangeCheck (onLeaf shape) 26240 320 = true := by decide +kernel
private theorem b26560 : rangeCheck (onLeaf shape) 0 26560 = true := more (i:=26240) (j:=320) b26240 t26240 rfl
private theorem t26560 : rangeCheck (onLeaf shape) 26560 320 = true := by decide +kernel
private theorem b26880 : rangeCheck (onLeaf shape) 0 26880 = true := more (i:=26560) (j:=320) b26560 t26560 rfl
private theorem t26880 : rangeCheck (onLeaf shape) 26880 320 = true := by decide +kernel
private theorem b27200 : rangeCheck (onLeaf shape) 0 27200 = true := more (i:=26880) (j:=320) b26880 t26880 rfl
private theorem t27200 : rangeCheck (onLeaf shape) 27200 320 = true := by decide +kernel
private theorem b27520 : rangeCheck (onLeaf shape) 0 27520 = true := more (i:=27200) (j:=320) b27200 t27200 rfl
private theorem t27520 : rangeCheck (onLeaf shape) 27520 320 = true := by decide +kernel
private theorem b27840 : rangeCheck (onLeaf shape) 0 27840 = true := more (i:=27520) (j:=320) b27520 t27520 rfl
private theorem t27840 : rangeCheck (onLeaf shape) 27840 320 = true := by decide +kernel
private theorem b28160 : rangeCheck (onLeaf shape) 0 28160 = true := more (i:=27840) (j:=320) b27840 t27840 rfl
private theorem t28160 : rangeCheck (onLeaf shape) 28160 320 = true := by decide +kernel
private theorem b28480 : rangeCheck (onLeaf shape) 0 28480 = true := more (i:=28160) (j:=320) b28160 t28160 rfl
private theorem t28480 : rangeCheck (onLeaf shape) 28480 320 = true := by decide +kernel
private theorem b28800 : rangeCheck (onLeaf shape) 0 28800 = true := more (i:=28480) (j:=320) b28480 t28480 rfl
private theorem t28800 : rangeCheck (onLeaf shape) 28800 320 = true := by decide +kernel
private theorem b29120 : rangeCheck (onLeaf shape) 0 29120 = true := more (i:=28800) (j:=320) b28800 t28800 rfl
private theorem t29120 : rangeCheck (onLeaf shape) 29120 320 = true := by decide +kernel
private theorem b29440 : rangeCheck (onLeaf shape) 0 29440 = true := more (i:=29120) (j:=320) b29120 t29120 rfl
private theorem t29440 : rangeCheck (onLeaf shape) 29440 320 = true := by decide +kernel
private theorem b29760 : rangeCheck (onLeaf shape) 0 29760 = true := more (i:=29440) (j:=320) b29440 t29440 rfl
private theorem t29760 : rangeCheck (onLeaf shape) 29760 320 = true := by decide +kernel
private theorem b30080 : rangeCheck (onLeaf shape) 0 30080 = true := more (i:=29760) (j:=320) b29760 t29760 rfl
private theorem t30080 : rangeCheck (onLeaf shape) 30080 320 = true := by decide +kernel
private theorem b30400 : rangeCheck (onLeaf shape) 0 30400 = true := more (i:=30080) (j:=320) b30080 t30080 rfl
private theorem t30400 : rangeCheck (onLeaf shape) 30400 320 = true := by decide +kernel
private theorem b30720 : rangeCheck (onLeaf shape) 0 30720 = true := more (i:=30400) (j:=320) b30400 t30400 rfl
private theorem t30720 : rangeCheck (onLeaf shape) 30720 320 = true := by decide +kernel
private theorem b31040 : rangeCheck (onLeaf shape) 0 31040 = true := more (i:=30720) (j:=320) b30720 t30720 rfl
private theorem t31040 : rangeCheck (onLeaf shape) 31040 320 = true := by decide +kernel
private theorem b31360 : rangeCheck (onLeaf shape) 0 31360 = true := more (i:=31040) (j:=320) b31040 t31040 rfl
private theorem t31360 : rangeCheck (onLeaf shape) 31360 320 = true := by decide +kernel
private theorem b31680 : rangeCheck (onLeaf shape) 0 31680 = true := more (i:=31360) (j:=320) b31360 t31360 rfl
private theorem t31680 : rangeCheck (onLeaf shape) 31680 320 = true := by decide +kernel
private theorem b32000 : rangeCheck (onLeaf shape) 0 32000 = true := more (i:=31680) (j:=320) b31680 t31680 rfl
private theorem t32000 : rangeCheck (onLeaf shape) 32000 320 = true := by decide +kernel
private theorem b32320 : rangeCheck (onLeaf shape) 0 32320 = true := more (i:=32000) (j:=320) b32000 t32000 rfl
private theorem t32320 : rangeCheck (onLeaf shape) 32320 320 = true := by decide +kernel
private theorem b32640 : rangeCheck (onLeaf shape) 0 32640 = true := more (i:=32320) (j:=320) b32320 t32320 rfl
private theorem t32640 : rangeCheck (onLeaf shape) 32640 320 = true := by decide +kernel
private theorem b32960 : rangeCheck (onLeaf shape) 0 32960 = true := more (i:=32640) (j:=320) b32640 t32640 rfl
private theorem t32960 : rangeCheck (onLeaf shape) 32960 320 = true := by decide +kernel
private theorem b33280 : rangeCheck (onLeaf shape) 0 33280 = true := more (i:=32960) (j:=320) b32960 t32960 rfl
private theorem t33280 : rangeCheck (onLeaf shape) 33280 320 = true := by decide +kernel
private theorem b33600 : rangeCheck (onLeaf shape) 0 33600 = true := more (i:=33280) (j:=320) b33280 t33280 rfl
private theorem t33600 : rangeCheck (onLeaf shape) 33600 320 = true := by decide +kernel
private theorem b33920 : rangeCheck (onLeaf shape) 0 33920 = true := more (i:=33600) (j:=320) b33600 t33600 rfl
private theorem t33920 : rangeCheck (onLeaf shape) 33920 320 = true := by decide +kernel
private theorem b34240 : rangeCheck (onLeaf shape) 0 34240 = true := more (i:=33920) (j:=320) b33920 t33920 rfl
private theorem t34240 : rangeCheck (onLeaf shape) 34240 320 = true := by decide +kernel
private theorem b34560 : rangeCheck (onLeaf shape) 0 34560 = true := more (i:=34240) (j:=320) b34240 t34240 rfl
private theorem t34560 : rangeCheck (onLeaf shape) 34560 320 = true := by decide +kernel
private theorem b34880 : rangeCheck (onLeaf shape) 0 34880 = true := more (i:=34560) (j:=320) b34560 t34560 rfl
private theorem t34880 : rangeCheck (onLeaf shape) 34880 320 = true := by decide +kernel
private theorem b35200 : rangeCheck (onLeaf shape) 0 35200 = true := more (i:=34880) (j:=320) b34880 t34880 rfl
private theorem t35200 : rangeCheck (onLeaf shape) 35200 320 = true := by decide +kernel
private theorem b35520 : rangeCheck (onLeaf shape) 0 35520 = true := more (i:=35200) (j:=320) b35200 t35200 rfl
private theorem t35520 : rangeCheck (onLeaf shape) 35520 320 = true := by decide +kernel
private theorem b35840 : rangeCheck (onLeaf shape) 0 35840 = true := more (i:=35520) (j:=320) b35520 t35520 rfl
private theorem t35840 : rangeCheck (onLeaf shape) 35840 320 = true := by decide +kernel
private theorem b36160 : rangeCheck (onLeaf shape) 0 36160 = true := more (i:=35840) (j:=320) b35840 t35840 rfl
private theorem t36160 : rangeCheck (onLeaf shape) 36160 320 = true := by decide +kernel
private theorem b36480 : rangeCheck (onLeaf shape) 0 36480 = true := more (i:=36160) (j:=320) b36160 t36160 rfl
private theorem t36480 : rangeCheck (onLeaf shape) 36480 320 = true := by decide +kernel
private theorem b36800 : rangeCheck (onLeaf shape) 0 36800 = true := more (i:=36480) (j:=320) b36480 t36480 rfl
private theorem t36800 : rangeCheck (onLeaf shape) 36800 320 = true := by decide +kernel
private theorem b37120 : rangeCheck (onLeaf shape) 0 37120 = true := more (i:=36800) (j:=320) b36800 t36800 rfl
private theorem t37120 : rangeCheck (onLeaf shape) 37120 320 = true := by decide +kernel
private theorem b37440 : rangeCheck (onLeaf shape) 0 37440 = true := more (i:=37120) (j:=320) b37120 t37120 rfl
private theorem t37440 : rangeCheck (onLeaf shape) 37440 320 = true := by decide +kernel
private theorem b37760 : rangeCheck (onLeaf shape) 0 37760 = true := more (i:=37440) (j:=320) b37440 t37440 rfl
private theorem t37760 : rangeCheck (onLeaf shape) 37760 320 = true := by decide +kernel
private theorem b38080 : rangeCheck (onLeaf shape) 0 38080 = true := more (i:=37760) (j:=320) b37760 t37760 rfl
private theorem t38080 : rangeCheck (onLeaf shape) 38080 320 = true := by decide +kernel
private theorem b38400 : rangeCheck (onLeaf shape) 0 38400 = true := more (i:=38080) (j:=320) b38080 t38080 rfl
private theorem t38400 : rangeCheck (onLeaf shape) 38400 320 = true := by decide +kernel
private theorem b38720 : rangeCheck (onLeaf shape) 0 38720 = true := more (i:=38400) (j:=320) b38400 t38400 rfl
private theorem t38720 : rangeCheck (onLeaf shape) 38720 320 = true := by decide +kernel
private theorem b39040 : rangeCheck (onLeaf shape) 0 39040 = true := more (i:=38720) (j:=320) b38720 t38720 rfl
private theorem t39040 : rangeCheck (onLeaf shape) 39040 320 = true := by decide +kernel
private theorem b39360 : rangeCheck (onLeaf shape) 0 39360 = true := more (i:=39040) (j:=320) b39040 t39040 rfl
private theorem t39360 : rangeCheck (onLeaf shape) 39360 320 = true := by decide +kernel
private theorem b39680 : rangeCheck (onLeaf shape) 0 39680 = true := more (i:=39360) (j:=320) b39360 t39360 rfl
private theorem t39680 : rangeCheck (onLeaf shape) 39680 320 = true := by decide +kernel
private theorem b40000 : rangeCheck (onLeaf shape) 0 40000 = true := more (i:=39680) (j:=320) b39680 t39680 rfl
private theorem t40000 : rangeCheck (onLeaf shape) 40000 320 = true := by decide +kernel
private theorem b40320 : rangeCheck (onLeaf shape) 0 40320 = true := more (i:=40000) (j:=320) b40000 t40000 rfl
private theorem t40320 : rangeCheck (onLeaf shape) 40320 320 = true := by decide +kernel
private theorem b40640 : rangeCheck (onLeaf shape) 0 40640 = true := more (i:=40320) (j:=320) b40320 t40320 rfl
private theorem t40640 : rangeCheck (onLeaf shape) 40640 320 = true := by decide +kernel
private theorem b40960 : rangeCheck (onLeaf shape) 0 40960 = true := more (i:=40640) (j:=320) b40640 t40640 rfl
private theorem t40960 : rangeCheck (onLeaf shape) 40960 320 = true := by decide +kernel
private theorem b41280 : rangeCheck (onLeaf shape) 0 41280 = true := more (i:=40960) (j:=320) b40960 t40960 rfl
private theorem t41280 : rangeCheck (onLeaf shape) 41280 320 = true := by decide +kernel
private theorem b41600 : rangeCheck (onLeaf shape) 0 41600 = true := more (i:=41280) (j:=320) b41280 t41280 rfl
private theorem t41600 : rangeCheck (onLeaf shape) 41600 320 = true := by decide +kernel
private theorem b41920 : rangeCheck (onLeaf shape) 0 41920 = true := more (i:=41600) (j:=320) b41600 t41600 rfl
private theorem t41920 : rangeCheck (onLeaf shape) 41920 320 = true := by decide +kernel
private theorem b42240 : rangeCheck (onLeaf shape) 0 42240 = true := more (i:=41920) (j:=320) b41920 t41920 rfl
private theorem t42240 : rangeCheck (onLeaf shape) 42240 320 = true := by decide +kernel
private theorem b42560 : rangeCheck (onLeaf shape) 0 42560 = true := more (i:=42240) (j:=320) b42240 t42240 rfl
private theorem t42560 : rangeCheck (onLeaf shape) 42560 320 = true := by decide +kernel
private theorem b42880 : rangeCheck (onLeaf shape) 0 42880 = true := more (i:=42560) (j:=320) b42560 t42560 rfl
private theorem t42880 : rangeCheck (onLeaf shape) 42880 320 = true := by decide +kernel
private theorem b43200 : rangeCheck (onLeaf shape) 0 43200 = true := more (i:=42880) (j:=320) b42880 t42880 rfl
private theorem t43200 : rangeCheck (onLeaf shape) 43200 320 = true := by decide +kernel
private theorem b43520 : rangeCheck (onLeaf shape) 0 43520 = true := more (i:=43200) (j:=320) b43200 t43200 rfl
private theorem t43520 : rangeCheck (onLeaf shape) 43520 320 = true := by decide +kernel
private theorem b43840 : rangeCheck (onLeaf shape) 0 43840 = true := more (i:=43520) (j:=320) b43520 t43520 rfl
private theorem t43840 : rangeCheck (onLeaf shape) 43840 320 = true := by decide +kernel
private theorem b44160 : rangeCheck (onLeaf shape) 0 44160 = true := more (i:=43840) (j:=320) b43840 t43840 rfl
private theorem t44160 : rangeCheck (onLeaf shape) 44160 320 = true := by decide +kernel
private theorem b44480 : rangeCheck (onLeaf shape) 0 44480 = true := more (i:=44160) (j:=320) b44160 t44160 rfl
private theorem t44480 : rangeCheck (onLeaf shape) 44480 320 = true := by decide +kernel
private theorem b44800 : rangeCheck (onLeaf shape) 0 44800 = true := more (i:=44480) (j:=320) b44480 t44480 rfl
private theorem t44800 : rangeCheck (onLeaf shape) 44800 320 = true := by decide +kernel
private theorem b45120 : rangeCheck (onLeaf shape) 0 45120 = true := more (i:=44800) (j:=320) b44800 t44800 rfl
private theorem t45120 : rangeCheck (onLeaf shape) 45120 320 = true := by decide +kernel
private theorem b45440 : rangeCheck (onLeaf shape) 0 45440 = true := more (i:=45120) (j:=320) b45120 t45120 rfl
private theorem t45440 : rangeCheck (onLeaf shape) 45440 320 = true := by decide +kernel
private theorem b45760 : rangeCheck (onLeaf shape) 0 45760 = true := more (i:=45440) (j:=320) b45440 t45440 rfl
private theorem t45760 : rangeCheck (onLeaf shape) 45760 320 = true := by decide +kernel
private theorem b46080 : rangeCheck (onLeaf shape) 0 46080 = true := more (i:=45760) (j:=320) b45760 t45760 rfl
private theorem t46080 : rangeCheck (onLeaf shape) 46080 320 = true := by decide +kernel
private theorem b46400 : rangeCheck (onLeaf shape) 0 46400 = true := more (i:=46080) (j:=320) b46080 t46080 rfl
private theorem t46400 : rangeCheck (onLeaf shape) 46400 320 = true := by decide +kernel
private theorem b46720 : rangeCheck (onLeaf shape) 0 46720 = true := more (i:=46400) (j:=320) b46400 t46400 rfl
private theorem t46720 : rangeCheck (onLeaf shape) 46720 320 = true := by decide +kernel
private theorem b47040 : rangeCheck (onLeaf shape) 0 47040 = true := more (i:=46720) (j:=320) b46720 t46720 rfl
private theorem t47040 : rangeCheck (onLeaf shape) 47040 320 = true := by decide +kernel
private theorem b47360 : rangeCheck (onLeaf shape) 0 47360 = true := more (i:=47040) (j:=320) b47040 t47040 rfl
private theorem t47360 : rangeCheck (onLeaf shape) 47360 320 = true := by decide +kernel
private theorem b47680 : rangeCheck (onLeaf shape) 0 47680 = true := more (i:=47360) (j:=320) b47360 t47360 rfl
private theorem t47680 : rangeCheck (onLeaf shape) 47680 320 = true := by decide +kernel
private theorem b48000 : rangeCheck (onLeaf shape) 0 48000 = true := more (i:=47680) (j:=320) b47680 t47680 rfl
private theorem t48000 : rangeCheck (onLeaf shape) 48000 320 = true := by decide +kernel
private theorem b48320 : rangeCheck (onLeaf shape) 0 48320 = true := more (i:=48000) (j:=320) b48000 t48000 rfl
private theorem t48320 : rangeCheck (onLeaf shape) 48320 320 = true := by decide +kernel
private theorem b48640 : rangeCheck (onLeaf shape) 0 48640 = true := more (i:=48320) (j:=320) b48320 t48320 rfl
private theorem t48640 : rangeCheck (onLeaf shape) 48640 320 = true := by decide +kernel
private theorem b48960 : rangeCheck (onLeaf shape) 0 48960 = true := more (i:=48640) (j:=320) b48640 t48640 rfl
private theorem t48960 : rangeCheck (onLeaf shape) 48960 320 = true := by decide +kernel
private theorem b49280 : rangeCheck (onLeaf shape) 0 49280 = true := more (i:=48960) (j:=320) b48960 t48960 rfl
private theorem t49280 : rangeCheck (onLeaf shape) 49280 320 = true := by decide +kernel
private theorem b49600 : rangeCheck (onLeaf shape) 0 49600 = true := more (i:=49280) (j:=320) b49280 t49280 rfl
private theorem t49600 : rangeCheck (onLeaf shape) 49600 320 = true := by decide +kernel
private theorem b49920 : rangeCheck (onLeaf shape) 0 49920 = true := more (i:=49600) (j:=320) b49600 t49600 rfl
private theorem t49920 : rangeCheck (onLeaf shape) 49920 320 = true := by decide +kernel
private theorem b50240 : rangeCheck (onLeaf shape) 0 50240 = true := more (i:=49920) (j:=320) b49920 t49920 rfl
private theorem t50240 : rangeCheck (onLeaf shape) 50240 320 = true := by decide +kernel
private theorem b50560 : rangeCheck (onLeaf shape) 0 50560 = true := more (i:=50240) (j:=320) b50240 t50240 rfl
private theorem t50560 : rangeCheck (onLeaf shape) 50560 320 = true := by decide +kernel
private theorem b50880 : rangeCheck (onLeaf shape) 0 50880 = true := more (i:=50560) (j:=320) b50560 t50560 rfl
private theorem t50880 : rangeCheck (onLeaf shape) 50880 320 = true := by decide +kernel
private theorem b51200 : rangeCheck (onLeaf shape) 0 51200 = true := more (i:=50880) (j:=320) b50880 t50880 rfl
private theorem t51200 : rangeCheck (onLeaf shape) 51200 320 = true := by decide +kernel
private theorem b51520 : rangeCheck (onLeaf shape) 0 51520 = true := more (i:=51200) (j:=320) b51200 t51200 rfl
private theorem t51520 : rangeCheck (onLeaf shape) 51520 320 = true := by decide +kernel
private theorem b51840 : rangeCheck (onLeaf shape) 0 51840 = true := more (i:=51520) (j:=320) b51520 t51520 rfl
private theorem t51840 : rangeCheck (onLeaf shape) 51840 320 = true := by decide +kernel
private theorem b52160 : rangeCheck (onLeaf shape) 0 52160 = true := more (i:=51840) (j:=320) b51840 t51840 rfl
private theorem t52160 : rangeCheck (onLeaf shape) 52160 320 = true := by decide +kernel
private theorem b52480 : rangeCheck (onLeaf shape) 0 52480 = true := more (i:=52160) (j:=320) b52160 t52160 rfl
private theorem t52480 : rangeCheck (onLeaf shape) 52480 320 = true := by decide +kernel
private theorem b52800 : rangeCheck (onLeaf shape) 0 52800 = true := more (i:=52480) (j:=320) b52480 t52480 rfl
private theorem t52800 : rangeCheck (onLeaf shape) 52800 320 = true := by decide +kernel
private theorem b53120 : rangeCheck (onLeaf shape) 0 53120 = true := more (i:=52800) (j:=320) b52800 t52800 rfl
private theorem t53120 : rangeCheck (onLeaf shape) 53120 320 = true := by decide +kernel
private theorem b53440 : rangeCheck (onLeaf shape) 0 53440 = true := more (i:=53120) (j:=320) b53120 t53120 rfl
private theorem t53440 : rangeCheck (onLeaf shape) 53440 320 = true := by decide +kernel
private theorem b53760 : rangeCheck (onLeaf shape) 0 53760 = true := more (i:=53440) (j:=320) b53440 t53440 rfl
private theorem t53760 : rangeCheck (onLeaf shape) 53760 320 = true := by decide +kernel
private theorem b54080 : rangeCheck (onLeaf shape) 0 54080 = true := more (i:=53760) (j:=320) b53760 t53760 rfl
private theorem t54080 : rangeCheck (onLeaf shape) 54080 320 = true := by decide +kernel
private theorem b54400 : rangeCheck (onLeaf shape) 0 54400 = true := more (i:=54080) (j:=320) b54080 t54080 rfl
private theorem t54400 : rangeCheck (onLeaf shape) 54400 320 = true := by decide +kernel
private theorem b54720 : rangeCheck (onLeaf shape) 0 54720 = true := more (i:=54400) (j:=320) b54400 t54400 rfl
private theorem t54720 : rangeCheck (onLeaf shape) 54720 320 = true := by decide +kernel
private theorem b55040 : rangeCheck (onLeaf shape) 0 55040 = true := more (i:=54720) (j:=320) b54720 t54720 rfl
private theorem t55040 : rangeCheck (onLeaf shape) 55040 320 = true := by decide +kernel
private theorem b55360 : rangeCheck (onLeaf shape) 0 55360 = true := more (i:=55040) (j:=320) b55040 t55040 rfl
private theorem t55360 : rangeCheck (onLeaf shape) 55360 320 = true := by decide +kernel
private theorem b55680 : rangeCheck (onLeaf shape) 0 55680 = true := more (i:=55360) (j:=320) b55360 t55360 rfl
private theorem t55680 : rangeCheck (onLeaf shape) 55680 320 = true := by decide +kernel
private theorem b56000 : rangeCheck (onLeaf shape) 0 56000 = true := more (i:=55680) (j:=320) b55680 t55680 rfl
private theorem t56000 : rangeCheck (onLeaf shape) 56000 320 = true := by decide +kernel
private theorem b56320 : rangeCheck (onLeaf shape) 0 56320 = true := more (i:=56000) (j:=320) b56000 t56000 rfl
private theorem t56320 : rangeCheck (onLeaf shape) 56320 320 = true := by decide +kernel
private theorem b56640 : rangeCheck (onLeaf shape) 0 56640 = true := more (i:=56320) (j:=320) b56320 t56320 rfl
private theorem t56640 : rangeCheck (onLeaf shape) 56640 320 = true := by decide +kernel
private theorem b56960 : rangeCheck (onLeaf shape) 0 56960 = true := more (i:=56640) (j:=320) b56640 t56640 rfl
private theorem t56960 : rangeCheck (onLeaf shape) 56960 320 = true := by decide +kernel
private theorem b57280 : rangeCheck (onLeaf shape) 0 57280 = true := more (i:=56960) (j:=320) b56960 t56960 rfl
private theorem t57280 : rangeCheck (onLeaf shape) 57280 320 = true := by decide +kernel
private theorem b57600 : rangeCheck (onLeaf shape) 0 57600 = true := more (i:=57280) (j:=320) b57280 t57280 rfl
private theorem t57600 : rangeCheck (onLeaf shape) 57600 320 = true := by decide +kernel
private theorem b57920 : rangeCheck (onLeaf shape) 0 57920 = true := more (i:=57600) (j:=320) b57600 t57600 rfl
private theorem t57920 : rangeCheck (onLeaf shape) 57920 320 = true := by decide +kernel
private theorem b58240 : rangeCheck (onLeaf shape) 0 58240 = true := more (i:=57920) (j:=320) b57920 t57920 rfl
private theorem t58240 : rangeCheck (onLeaf shape) 58240 320 = true := by decide +kernel
private theorem b58560 : rangeCheck (onLeaf shape) 0 58560 = true := more (i:=58240) (j:=320) b58240 t58240 rfl
private theorem t58560 : rangeCheck (onLeaf shape) 58560 320 = true := by decide +kernel
private theorem b58880 : rangeCheck (onLeaf shape) 0 58880 = true := more (i:=58560) (j:=320) b58560 t58560 rfl
private theorem t58880 : rangeCheck (onLeaf shape) 58880 320 = true := by decide +kernel
private theorem b59200 : rangeCheck (onLeaf shape) 0 59200 = true := more (i:=58880) (j:=320) b58880 t58880 rfl
private theorem t59200 : rangeCheck (onLeaf shape) 59200 320 = true := by decide +kernel
private theorem b59520 : rangeCheck (onLeaf shape) 0 59520 = true := more (i:=59200) (j:=320) b59200 t59200 rfl
private theorem t59520 : rangeCheck (onLeaf shape) 59520 320 = true := by decide +kernel
private theorem b59840 : rangeCheck (onLeaf shape) 0 59840 = true := more (i:=59520) (j:=320) b59520 t59520 rfl
private theorem t59840 : rangeCheck (onLeaf shape) 59840 320 = true := by decide +kernel
private theorem b60160 : rangeCheck (onLeaf shape) 0 60160 = true := more (i:=59840) (j:=320) b59840 t59840 rfl
private theorem t60160 : rangeCheck (onLeaf shape) 60160 320 = true := by decide +kernel
private theorem b60480 : rangeCheck (onLeaf shape) 0 60480 = true := more (i:=60160) (j:=320) b60160 t60160 rfl
private theorem t60480 : rangeCheck (onLeaf shape) 60480 320 = true := by decide +kernel
private theorem b60800 : rangeCheck (onLeaf shape) 0 60800 = true := more (i:=60480) (j:=320) b60480 t60480 rfl
private theorem t60800 : rangeCheck (onLeaf shape) 60800 320 = true := by decide +kernel
private theorem b61120 : rangeCheck (onLeaf shape) 0 61120 = true := more (i:=60800) (j:=320) b60800 t60800 rfl
private theorem t61120 : rangeCheck (onLeaf shape) 61120 320 = true := by decide +kernel
private theorem b61440 : rangeCheck (onLeaf shape) 0 61440 = true := more (i:=61120) (j:=320) b61120 t61120 rfl
private theorem t61440 : rangeCheck (onLeaf shape) 61440 320 = true := by decide +kernel
private theorem b61760 : rangeCheck (onLeaf shape) 0 61760 = true := more (i:=61440) (j:=320) b61440 t61440 rfl
private theorem t61760 : rangeCheck (onLeaf shape) 61760 320 = true := by decide +kernel
private theorem b62080 : rangeCheck (onLeaf shape) 0 62080 = true := more (i:=61760) (j:=320) b61760 t61760 rfl
private theorem t62080 : rangeCheck (onLeaf shape) 62080 320 = true := by decide +kernel
private theorem b62400 : rangeCheck (onLeaf shape) 0 62400 = true := more (i:=62080) (j:=320) b62080 t62080 rfl
private theorem t62400 : rangeCheck (onLeaf shape) 62400 320 = true := by decide +kernel
private theorem b62720 : rangeCheck (onLeaf shape) 0 62720 = true := more (i:=62400) (j:=320) b62400 t62400 rfl
private theorem t62720 : rangeCheck (onLeaf shape) 62720 320 = true := by decide +kernel
private theorem b63040 : rangeCheck (onLeaf shape) 0 63040 = true := more (i:=62720) (j:=320) b62720 t62720 rfl
private theorem t63040 : rangeCheck (onLeaf shape) 63040 320 = true := by decide +kernel
private theorem b63360 : rangeCheck (onLeaf shape) 0 63360 = true := more (i:=63040) (j:=320) b63040 t63040 rfl
private theorem t63360 : rangeCheck (onLeaf shape) 63360 320 = true := by decide +kernel
private theorem b63680 : rangeCheck (onLeaf shape) 0 63680 = true := more (i:=63360) (j:=320) b63360 t63360 rfl
private theorem t63680 : rangeCheck (onLeaf shape) 63680 320 = true := by decide +kernel
private theorem b64000 : rangeCheck (onLeaf shape) 0 64000 = true := more (i:=63680) (j:=320) b63680 t63680 rfl
private theorem t64000 : rangeCheck (onLeaf shape) 64000 320 = true := by decide +kernel
private theorem b64320 : rangeCheck (onLeaf shape) 0 64320 = true := more (i:=64000) (j:=320) b64000 t64000 rfl
private theorem t64320 : rangeCheck (onLeaf shape) 64320 320 = true := by decide +kernel
private theorem b64640 : rangeCheck (onLeaf shape) 0 64640 = true := more (i:=64320) (j:=320) b64320 t64320 rfl
private theorem t64640 : rangeCheck (onLeaf shape) 64640 320 = true := by decide +kernel
private theorem b64960 : rangeCheck (onLeaf shape) 0 64960 = true := more (i:=64640) (j:=320) b64640 t64640 rfl
private theorem t64960 : rangeCheck (onLeaf shape) 64960 176 = true := by decide +kernel
private theorem b65136 : rangeCheck (onLeaf shape) 0 65136 = true := more (i:=64960) (j:=176) b64960 t64960 rfl
theorem ShapeChecks_ok (i : Nat) (hi : i < 65136) : (onLeaf shape) i = true :=
  range_ok b65136 i (Nat.zero_le i) (by omega)
#print axioms ShapeChecks_ok
end Forest
