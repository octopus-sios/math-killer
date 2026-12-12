import Conjectures.DysonSix.Evaluate

namespace DysonSix.Raw
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192

private theorem block0 : test 0 32 = true := by decide +kernel
private theorem block32 : test 32 32 = true := by decide +kernel
private theorem block64 : test 64 32 = true := by decide +kernel
private theorem block96 : test 96 32 = true := by decide +kernel
private theorem block128 : test 128 32 = true := by decide +kernel
private theorem block160 : test 160 32 = true := by decide +kernel
private theorem block192 : test 192 32 = true := by decide +kernel
private theorem block224 : test 224 32 = true := by decide +kernel
private theorem block256 : test 256 32 = true := by decide +kernel
private theorem block288 : test 288 32 = true := by decide +kernel
private theorem block320 : test 320 32 = true := by decide +kernel
private theorem block352 : test 352 32 = true := by decide +kernel
private theorem block384 : test 384 32 = true := by decide +kernel
private theorem block416 : test 416 32 = true := by decide +kernel
private theorem block448 : test 448 32 = true := by decide +kernel
private theorem block480 : test 480 32 = true := by decide +kernel
private theorem block512 : test 512 32 = true := by decide +kernel
private theorem block544 : test 544 32 = true := by decide +kernel
private theorem block576 : test 576 32 = true := by decide +kernel
private theorem block608 : test 608 32 = true := by decide +kernel
private theorem block640 : test 640 32 = true := by decide +kernel
private theorem block672 : test 672 32 = true := by decide +kernel
private theorem block704 : test 704 32 = true := by decide +kernel
private theorem block736 : test 736 32 = true := by decide +kernel
private theorem block768 : test 768 32 = true := by decide +kernel
private theorem block800 : test 800 32 = true := by decide +kernel
private theorem block832 : test 832 32 = true := by decide +kernel
private theorem block864 : test 864 32 = true := by decide +kernel
private theorem block896 : test 896 32 = true := by decide +kernel
private theorem block928 : test 928 32 = true := by decide +kernel
private theorem block960 : test 960 32 = true := by decide +kernel
private theorem block992 : test 992 32 = true := by decide +kernel
private theorem block1024 : test 1024 32 = true := by decide +kernel
private theorem block1056 : test 1056 32 = true := by decide +kernel
private theorem block1088 : test 1088 32 = true := by decide +kernel
private theorem block1120 : test 1120 32 = true := by decide +kernel
private theorem block1152 : test 1152 32 = true := by decide +kernel
private theorem block1184 : test 1184 32 = true := by decide +kernel
private theorem block1216 : test 1216 32 = true := by decide +kernel
private theorem block1248 : test 1248 32 = true := by decide +kernel
private theorem block1280 : test 1280 32 = true := by decide +kernel
private theorem block1312 : test 1312 32 = true := by decide +kernel
private theorem block1344 : test 1344 32 = true := by decide +kernel
private theorem block1376 : test 1376 32 = true := by decide +kernel
private theorem block1408 : test 1408 32 = true := by decide +kernel
private theorem block1440 : test 1440 32 = true := by decide +kernel
private theorem block1472 : test 1472 32 = true := by decide +kernel
private theorem block1504 : test 1504 32 = true := by decide +kernel
private theorem block1536 : test 1536 32 = true := by decide +kernel
private theorem block1568 : test 1568 32 = true := by decide +kernel
private theorem block1600 : test 1600 32 = true := by decide +kernel
private theorem block1632 : test 1632 32 = true := by decide +kernel
private theorem block1664 : test 1664 32 = true := by decide +kernel
private theorem block1696 : test 1696 32 = true := by decide +kernel
private theorem block1728 : test 1728 32 = true := by decide +kernel
private theorem block1760 : test 1760 32 = true := by decide +kernel
private theorem block1792 : test 1792 32 = true := by decide +kernel
private theorem block1824 : test 1824 32 = true := by decide +kernel
private theorem block1856 : test 1856 32 = true := by decide +kernel
private theorem block1888 : test 1888 32 = true := by decide +kernel
private theorem block1920 : test 1920 32 = true := by decide +kernel
private theorem block1952 : test 1952 32 = true := by decide +kernel
private theorem block1984 : test 1984 32 = true := by decide +kernel
private theorem block2016 : test 2016 32 = true := by decide +kernel
private theorem block2048 : test 2048 32 = true := by decide +kernel
private theorem block2080 : test 2080 32 = true := by decide +kernel
private theorem block2112 : test 2112 32 = true := by decide +kernel
private theorem block2144 : test 2144 32 = true := by decide +kernel
private theorem block2176 : test 2176 32 = true := by decide +kernel
private theorem block2208 : test 2208 32 = true := by decide +kernel
private theorem block2240 : test 2240 32 = true := by decide +kernel
private theorem block2272 : test 2272 32 = true := by decide +kernel
private theorem block2304 : test 2304 32 = true := by decide +kernel
private theorem block2336 : test 2336 32 = true := by decide +kernel
private theorem block2368 : test 2368 32 = true := by decide +kernel
private theorem block2400 : test 2400 32 = true := by decide +kernel
private theorem block2432 : test 2432 32 = true := by decide +kernel
private theorem block2464 : test 2464 32 = true := by decide +kernel
private theorem block2496 : test 2496 32 = true := by decide +kernel
private theorem block2528 : test 2528 32 = true := by decide +kernel
private theorem block2560 : test 2560 32 = true := by decide +kernel
private theorem block2592 : test 2592 32 = true := by decide +kernel
private theorem block2624 : test 2624 32 = true := by decide +kernel
private theorem block2656 : test 2656 32 = true := by decide +kernel
private theorem block2688 : test 2688 32 = true := by decide +kernel
private theorem block2720 : test 2720 32 = true := by decide +kernel
private theorem block2752 : test 2752 32 = true := by decide +kernel
private theorem block2784 : test 2784 32 = true := by decide +kernel
private theorem block2816 : test 2816 32 = true := by decide +kernel
private theorem block2848 : test 2848 32 = true := by decide +kernel
private theorem block2880 : test 2880 32 = true := by decide +kernel
private theorem block2912 : test 2912 32 = true := by decide +kernel
private theorem block2944 : test 2944 32 = true := by decide +kernel
private theorem block2976 : test 2976 32 = true := by decide +kernel
private theorem block3008 : test 3008 32 = true := by decide +kernel
private theorem block3040 : test 3040 32 = true := by decide +kernel
private theorem block3072 : test 3072 32 = true := by decide +kernel
private theorem block3104 : test 3104 32 = true := by decide +kernel
private theorem block3136 : test 3136 32 = true := by decide +kernel
private theorem block3168 : test 3168 32 = true := by decide +kernel
private theorem block3200 : test 3200 32 = true := by decide +kernel
private theorem block3232 : test 3232 32 = true := by decide +kernel
private theorem block3264 : test 3264 32 = true := by decide +kernel
private theorem block3296 : test 3296 32 = true := by decide +kernel
private theorem block3328 : test 3328 32 = true := by decide +kernel
private theorem block3360 : test 3360 32 = true := by decide +kernel
private theorem block3392 : test 3392 32 = true := by decide +kernel
private theorem block3424 : test 3424 32 = true := by decide +kernel
private theorem block3456 : test 3456 32 = true := by decide +kernel
private theorem block3488 : test 3488 32 = true := by decide +kernel
private theorem block3520 : test 3520 32 = true := by decide +kernel
private theorem block3552 : test 3552 32 = true := by decide +kernel
private theorem block3584 : test 3584 32 = true := by decide +kernel
private theorem block3616 : test 3616 32 = true := by decide +kernel
private theorem block3648 : test 3648 32 = true := by decide +kernel
private theorem block3680 : test 3680 32 = true := by decide +kernel
private theorem block3712 : test 3712 32 = true := by decide +kernel
private theorem block3744 : test 3744 32 = true := by decide +kernel
private theorem block3776 : test 3776 32 = true := by decide +kernel
private theorem block3808 : test 3808 32 = true := by decide +kernel
private theorem block3840 : test 3840 32 = true := by decide +kernel
private theorem block3872 : test 3872 32 = true := by decide +kernel
private theorem block3904 : test 3904 32 = true := by decide +kernel
private theorem block3936 : test 3936 32 = true := by decide +kernel
private theorem block3968 : test 3968 32 = true := by decide +kernel
private theorem block4000 : test 4000 32 = true := by decide +kernel
private theorem block4032 : test 4032 32 = true := by decide +kernel
private theorem block4064 : test 4064 32 = true := by decide +kernel
private theorem block4096 : test 4096 32 = true := by decide +kernel
private theorem block4128 : test 4128 32 = true := by decide +kernel
private theorem block4160 : test 4160 32 = true := by decide +kernel
private theorem block4192 : test 4192 32 = true := by decide +kernel
private theorem block4224 : test 4224 32 = true := by decide +kernel
private theorem block4256 : test 4256 32 = true := by decide +kernel
private theorem block4288 : test 4288 32 = true := by decide +kernel
private theorem block4320 : test 4320 32 = true := by decide +kernel
private theorem block4352 : test 4352 32 = true := by decide +kernel
private theorem block4384 : test 4384 32 = true := by decide +kernel
private theorem block4416 : test 4416 32 = true := by decide +kernel
private theorem block4448 : test 4448 32 = true := by decide +kernel
private theorem block4480 : test 4480 32 = true := by decide +kernel
private theorem block4512 : test 4512 32 = true := by decide +kernel
private theorem block4544 : test 4544 32 = true := by decide +kernel
private theorem block4576 : test 4576 32 = true := by decide +kernel
private theorem block4608 : test 4608 32 = true := by decide +kernel
private theorem block4640 : test 4640 32 = true := by decide +kernel
private theorem block4672 : test 4672 32 = true := by decide +kernel
private theorem block4704 : test 4704 32 = true := by decide +kernel
private theorem block4736 : test 4736 32 = true := by decide +kernel
private theorem block4768 : test 4768 32 = true := by decide +kernel
private theorem block4800 : test 4800 32 = true := by decide +kernel
private theorem block4832 : test 4832 32 = true := by decide +kernel
private theorem block4864 : test 4864 32 = true := by decide +kernel
private theorem block4896 : test 4896 32 = true := by decide +kernel
private theorem block4928 : test 4928 32 = true := by decide +kernel
private theorem block4960 : test 4960 32 = true := by decide +kernel
private theorem block4992 : test 4992 32 = true := by decide +kernel
private theorem block5024 : test 5024 32 = true := by decide +kernel
private theorem block5056 : test 5056 32 = true := by decide +kernel
private theorem block5088 : test 5088 32 = true := by decide +kernel
private theorem block5120 : test 5120 32 = true := by decide +kernel
private theorem block5152 : test 5152 32 = true := by decide +kernel
private theorem block5184 : test 5184 32 = true := by decide +kernel
private theorem block5216 : test 5216 24 = true := by decide +kernel

theorem checked : From 0 :=
  merge block0 (
  merge block32 (
  merge block64 (
  merge block96 (
  merge block128 (
  merge block160 (
  merge block192 (
  merge block224 (
  merge block256 (
  merge block288 (
  merge block320 (
  merge block352 (
  merge block384 (
  merge block416 (
  merge block448 (
  merge block480 (
  merge block512 (
  merge block544 (
  merge block576 (
  merge block608 (
  merge block640 (
  merge block672 (
  merge block704 (
  merge block736 (
  merge block768 (
  merge block800 (
  merge block832 (
  merge block864 (
  merge block896 (
  merge block928 (
  merge block960 (
  merge block992 (
  merge block1024 (
  merge block1056 (
  merge block1088 (
  merge block1120 (
  merge block1152 (
  merge block1184 (
  merge block1216 (
  merge block1248 (
  merge block1280 (
  merge block1312 (
  merge block1344 (
  merge block1376 (
  merge block1408 (
  merge block1440 (
  merge block1472 (
  merge block1504 (
  merge block1536 (
  merge block1568 (
  merge block1600 (
  merge block1632 (
  merge block1664 (
  merge block1696 (
  merge block1728 (
  merge block1760 (
  merge block1792 (
  merge block1824 (
  merge block1856 (
  merge block1888 (
  merge block1920 (
  merge block1952 (
  merge block1984 (
  merge block2016 (
  merge block2048 (
  merge block2080 (
  merge block2112 (
  merge block2144 (
  merge block2176 (
  merge block2208 (
  merge block2240 (
  merge block2272 (
  merge block2304 (
  merge block2336 (
  merge block2368 (
  merge block2400 (
  merge block2432 (
  merge block2464 (
  merge block2496 (
  merge block2528 (
  merge block2560 (
  merge block2592 (
  merge block2624 (
  merge block2656 (
  merge block2688 (
  merge block2720 (
  merge block2752 (
  merge block2784 (
  merge block2816 (
  merge block2848 (
  merge block2880 (
  merge block2912 (
  merge block2944 (
  merge block2976 (
  merge block3008 (
  merge block3040 (
  merge block3072 (
  merge block3104 (
  merge block3136 (
  merge block3168 (
  merge block3200 (
  merge block3232 (
  merge block3264 (
  merge block3296 (
  merge block3328 (
  merge block3360 (
  merge block3392 (
  merge block3424 (
  merge block3456 (
  merge block3488 (
  merge block3520 (
  merge block3552 (
  merge block3584 (
  merge block3616 (
  merge block3648 (
  merge block3680 (
  merge block3712 (
  merge block3744 (
  merge block3776 (
  merge block3808 (
  merge block3840 (
  merge block3872 (
  merge block3904 (
  merge block3936 (
  merge block3968 (
  merge block4000 (
  merge block4032 (
  merge block4064 (
  merge block4096 (
  merge block4128 (
  merge block4160 (
  merge block4192 (
  merge block4224 (
  merge block4256 (
  merge block4288 (
  merge block4320 (
  merge block4352 (
  merge block4384 (
  merge block4416 (
  merge block4448 (
  merge block4480 (
  merge block4512 (
  merge block4544 (
  merge block4576 (
  merge block4608 (
  merge block4640 (
  merge block4672 (
  merge block4704 (
  merge block4736 (
  merge block4768 (
  merge block4800 (
  merge block4832 (
  merge block4864 (
  merge block4896 (
  merge block4928 (
  merge block4960 (
  merge block4992 (
  merge block5024 (
  merge block5056 (
  merge block5088 (
  merge block5120 (
  merge block5152 (
  merge block5184 (
  merge block5216 (done))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end DysonSix.Raw
