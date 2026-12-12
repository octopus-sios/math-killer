import Conjectures.Sheehan.Seed

namespace Sheehan.Sheet
open Cube

def d0_ := vacant 0

def d1_0 := vacant 1

def d2_00 := vacant 2

def d2_22 : Block :=
  reference 2 22 1 [
    path 0 0 1 0 1 1,
    tour 2 0 1 0]

def d3_000 := vacant 3

def d3_112 : Block :=
  reference 3 112 1 [
    path 0 1 2 0 0 1,
    path 0 0 1 0 1 0,
    path 4 0 1 0 1 0,
    path 0 0 2 0 0 1]

def d3_123 : Block :=
  reference 3 123 1 [
    path 0 1 2 0 0 1,
    path 4 0 1 0 0 1,
    path 0 0 2 0 1 0,
    path 2 0 2 0 1 0]

def d3_222 : Block :=
  reference 3 222 2 [
    path 0 1 2 2 3 0,
    path 1 1 2 0 3 0,
    path 0 0 1 2 3 0,
    path 4 0 1 0 3 0,
    path 0 0 2 2 3 0,
    path 2 0 2 0 3 0,
    tour 3 2 0 0]

def d3_224 : Block :=
  reference 3 224 1 [
    path 4 0 1 0 1 1,
    tour 3 0 1 0]

def d3_233 : Block :=
  reference 3 233 3 [
    path 0 1 2 0 1 4,
    path 1 1 2 0 6 7,
    path 4 0 1 0 7 7,
    path 2 0 2 0 7 7,
    tour 3 0 1 2]

def d4_0000 := vacant 4

def d4_0112 : Block :=
  reference 4 112 1 [
    path 0 2 3 0 0 1,
    path 0 1 2 0 1 0,
    path 8 1 2 0 1 0,
    path 0 1 3 0 0 1]

def d4_0123 : Block :=
  reference 4 123 1 [
    path 0 2 3 0 0 1,
    path 8 1 2 0 0 1,
    path 0 1 3 0 1 0,
    path 4 1 3 0 1 0]

def d4_0222 : Block :=
  reference 4 222 1 [
    path 0 2 3 0 1 0,
    path 2 2 3 0 1 0,
    path 0 1 2 0 1 0,
    path 8 1 2 0 1 0,
    path 0 1 3 0 1 0,
    path 4 1 3 0 1 0]

def d4_0233 : Block :=
  reference 4 233 1 [
    path 0 2 3 0 1 0,
    path 2 2 3 0 0 1,
    path 8 1 2 0 1 1,
    path 4 1 3 0 1 1]

def d4_1111 : Block :=
  reference 4 1111 5 [
    path 0 2 3 1 0x1e 0x10,
    path 0 1 2 5 0x16 0x18,
    path 0 1 3 5 0x16 0x18,
    path 0 0 1 1 0x16 0x10,
    paths 0 0 1 2 3 2 8 0x10,
    path 0 0 2 5 0x16 0x18,
    paths 0 0 2 1 3 2 0x14 0x10,
    path 0 0 3 5 6 8,
    paths 0 0 3 1 2 2 4 0]

def d4_1113 : Block :=
  reference 4 1113 6 [
    path 0 2 3 0 0x3f 0x38,
    path 8 1 2 2 0x2b 0x3c,
    path 0 1 3 2 0x3b 0x3c,
    path 8 0 1 0 0x3b 0x38,
    paths 0 0 1 2 3 1 0x14 0x38,
    path 8 0 2 2 0x1b 0x1c,
    paths 0 0 2 1 3 1 0x1a 0x18,
    path 0 0 3 2 0x23 0x24,
    paths 0 0 3 1 2 1 0x32 0x20]

def d4_1122 : Block :=
  reference 4 1122 45 [
    path 0 2 3 2 0x1fffdfff7f87 0x1fffdffffff8,
    path 0 1 2 0x93 0x18c1ac5963ec 0x1fff7fbffc00,
    path 8 1 2 0x93 0x1a81fa5973ec 0x1beebfffec00,
    path 0 1 3 0x91 0x1ff9dfe76cfe 0x1fffdfa7ff00,
    path 4 1 3 0x83 0x1ea9bfe57ffc 0x1ffa7fe7ec00,
    path 0 0 1 3 0x1cb03e4d0370 0x1fecbe1f8000,
    path 8 0 1 0x13 0x14b06800a3e8 0x1f7f685f7400,
    path 4 0 1 0x13 0x1411920922c8 0x12c732ffb800,
    path 12 0 1 0x12 0x1c8300020180 0xf54debd6c00,
    paths 0 0 1 2 3 0xc2 0xee910e05f8c 0x1a7fd0a36800,
    path 0 0 2 0x91 0x1774b6a400fe 0x177ef7e60f00,
    path 8 0 2 0x83 0x1df17ea173bc 0x1fff7fa7fc40,
    paths 0 0 2 1 3 0x51 0x10bbff9961e8 0xfeb3fddfc00,
    path 0 0 3 0x93 0xc985fb90fec 0xf9e5ff98c00,
    path 4 0 3 0x93 0x14f9e3393eac 0x15ffe73fbd40,
    paths 0 0 3 1 2 0x51 0x1f34af2720fa 0x1ff5ff67bf00]

def d4_1124 : Block :=
  reference 4 1124 3 [
    path 8 1 2 4 2 7,
    path 8 0 1 4 6 1,
    path 12 0 1 0 5 2,
    path 8 0 2 4 3 7]

def d4_1133 : Block :=
  reference 4 1133 14 [
    path 0 2 3 0xa2 0x3c0b 0x3db4,
    path 8 1 2 0x21 0x3e71 0x3fde,
    path 4 1 3 0x81 0x3f59 0x3ffe,
    path 12 0 1 2 0x2dc3 0x2fe4,
    paths 0 0 1 2 3 2 0x2a34 0x2d88,
    path 8 0 2 0x81 0x3f51 0x3ffe,
    paths 0 0 2 1 3 0x22 0x2627 0x3fc0,
    path 4 0 3 0x23 0x1279 0x13de,
    paths 0 0 3 1 2 0x20 0x1247 0x3240]

def d4_1223 : Block :=
  reference 4 1223 80 [
    path 0 2 3 0x402506 0xfffe2ffdf1068b4237fd 0xffefffffffffbcbe0800,
    path 2 2 3 0x401606 0xbff3fd79ff0fef43c76f 0xbff3ff7fffffffbff890,
    path 8 1 2 0x2408 0xffffffffbffffff7dae4 0xffffffffbfffffffffff,
    path 0 1 3 0x2504 0xbff3ef9fbfc7bdb43f3f 0xbff3ff9fbfc7befc08c0,
    path 4 1 3 0x40160c 0xdf8eff79efffffe4efaf 0xdf9fff7fefffffbcf850,
    path 8 0 1 0x403104 0xfbec7fe93efd74c7bff7 0xffeefffabefd7f8fc808,
    path 12 0 1 0x260e 0xeefd2aad5b4fd6c7fbf5 0xeff97beedb7fbcbf8800,
    paths 0 0 1 2 3 0x3410 0xbfffe2beeb0bbef18757 0xfb7feffeff1fdffdf8e0,
    path 8 0 2 0x40110e 0xcffbfbd9debd5e21b35f 0xeffffbfbdefd7ff5cce0,
    path 10 0 2 0x2606 0xdcee7e8df7a5fa01f7bd 0xfdeefffdfffd9cfd8840,
    paths 0 0 2 1 3 0x401012 0xeeb53db5f7f9c6c2a7d5 0xfcffbde5f7fce1aed808,
    path 0 0 3 0x220a 0x561f4f306e00076035f0 0x7fffefebfe7c043a0000,
    path 4 0 3 0x3002 0x6af652941f208440b7fd 0x6bebf2dfdfbed73ec000,
    path 2 0 3 0x40140a 0x6024db56109e208b375 0x3760ddee7179e933c800,
    path 6 0 3 0x40040a 0x70ff04011001401001e4 0x7aff945236bbb8278800,
    paths 0 0 3 1 2 0x51c 0x77dfdced1cfe590569af 0xf7fdd7ff9dfffe158200]

def d4_1234 : Block :=
  reference 4 1234 5 [
    path 8 1 2 0 0x1f 0x1f,
    path 12 0 1 8 7 0x1f,
    path 8 0 2 0xa 0x12 0x1d,
    path 10 0 2 0xe 0x1c 0x13]

def d4_1333 : Block :=
  reference 4 1333 7 [
    path 2 2 3 0 0x6c 0x7f,
    path 8 1 2 0 0x7e 0x7f,
    path 4 1 3 0 0x5a 0x5b,
    path 12 0 1 0 0x3e 0x7f,
    paths 0 0 1 2 3 2 0x21 0x2c,
    path 10 0 2 0 0x7e 0x7f,
    paths 0 0 2 1 3 2 0x59 0x7a,
    path 6 0 3 0 0x76 0x77,
    paths 0 0 3 1 2 2 0x75 0x76]

def d4_2222 : Block :=
  reference 4 2222 29 [
    path 0 2 3 0x46 0x12681e68 0x1f9e0010,
    path 2 2 3 0x46 0x129df69 0x1edfe190,
    path 0 1 2 0x22 0x1e1e026c 0x1f7e1c50,
    path 8 1 2 0x62 0xcbdc76d 0x1ffff990,
    path 0 1 3 2 0xc3c0864 0xd7c1868,
    path 4 1 3 0x860 0x1f7fe06f 0x1f7ffe80,
    path 1 2 3 0x4c 0x1efdfe0f 0x1ffff8f0,
    path 3 2 3 0x22 0xd7d37ac 0x1fbed950,
    path 1 1 2 0x868 0x1effe24f 0x1ffffcb0,
    path 9 1 2 6 0x46d67c8 0x176ed970,
    path 1 1 3 0x200040 0x499e82f 0x5f9f0c0,
    path 5 1 3 0x40 0x1f6ed08c 0x1eafde60,
    path 0 0 1 0x62 0x1a3e046c 0x1b7e1e10,
    path 8 0 1 0x200062 0x169fc12d 0x17ffffd0,
    path 4 0 1 0x48 0xd7fe84f 0xd7ffeb0,
    path 12 0 1 0x806 0x1f2f29a8 0x1fee1750,
    paths 0 0 1 2 3 4 0x1effb96f 0x1ffffbe8,
    path 0 0 2 0x20 0x6a006e 0x5da1e40,
    path 8 0 2 0x60 0x1efde12f 0x1ffdffc0,
    path 2 0 2 0x840 0x1323e96f 0x17d3f780,
    path 10 0 2 0x840 0x1d3ec8ae 0x1dfed440,
    paths 0 0 2 1 3 0 0x1ff7f637 0x1ff7d6d0,
    path 0 0 3 0x46 0x1aa61808 0x1ee60e70,
    path 4 0 3 0x6c 0x5f3f46f 0xdf7fe90,
    path 2 0 3 0x46 0x1aafd169 0x1fafef90,
    path 6 0 3 0x822 0x16fb79ec 0x1ffe5710,
    paths 0 0 3 1 2 4 0x1b5ffd6f 0x1bffffe8,
    tour 4 0x820 0x8001440 0x182ec100]

def d4_2224 : Block :=
  reference 4 2224 6 [
    path 8 1 2 8 5 0x3f,
    path 9 1 2 4 2 0x3f,
    path 8 0 1 8 0x35 0x3f,
    path 12 0 1 0 0x36 0x3f,
    path 8 0 2 0 0x3d 0x3f,
    path 10 0 2 0 0x36 0x3f,
    tour 4 8 0x24 0]

def d4_2233 : Block :=
  reference 4 2233 58 [
    path 0 2 3 0x20020 0x2b08651100fdb58 0x2fd99bf34000400,
    path 2 2 3 0x20024 0x28a664088fffb5d 0x2fff9bffef02482,
    path 8 1 2 0x20000001021 0x3fff4b9baf7b863 0x3fffffffffdef9e,
    path 4 1 3 5 0x3fdfff744dfff43 0x3fdfff745dffffe,
    path 1 2 3 0x20000001804 0x25ce4db983dc31d 0x25def9fbc335ce0,
    path 3 2 3 0x60000011020 0x6642c000cc823d 0x2664d9f76e37c42,
    path 9 1 2 0x8015 0x3fff6e33af37e53 0x3fffffffffff9ee,
    path 5 1 3 0x8025 0x393ff39ccff7f67 0x393ff7fcdffffda,
    path 12 0 1 0 0x3ff7fffffffffff 0x3ff7fffffffffff,
    paths 0 0 1 2 3 0x69 0x27b76eec68b7bbb 0x3ff7effcefb7d44,
    path 8 0 2 0x2002d 0x3ff6ff9cbbdbe01 0x3ff7ff9cffffffe,
    path 10 0 2 0x28025 0x3ffefff4b751e05 0x3ffffffcffffffa,
    paths 0 0 2 1 3 0x20078 0x3bdd69ffdf5fd7d 0x3fdf5fff9ffa282,
    path 4 0 3 9 0x1cd76e675dfff41 0x1cd7fee75dffffe,
    path 6 0 3 0x9035 0x3f7f6f3ffff6f31 0x3f7ffffffffffce,
    paths 0 0 3 1 2 0x68 0x1debb53cf74ff29 0x3febbb7cfb6fed6,
    tour 4 0x40000038034 0x3e086490242be48 0x3e2f91f47bd4000]

def d4_2244 : Block :=
  reference 4 2244 2 [
    path 12 0 1 0 3 3,
    tour 4 0 2 1]

def d4_2334 : Block :=
  reference 4 2334 6 [
    path 8 1 2 9 8 0x27,
    path 9 1 2 0 0x3d 0x3f,
    path 12 0 1 0 0x3f 0x3f,
    path 10 0 2 0 0x3f 0x3f,
    tour 4 8 0xb 0x17]

def d4_3333 : Block :=
  reference 4 3333 4 [
    path 3 2 3 0 7 0xf,
    path 9 1 2 0 0xf 0xf,
    path 5 1 3 0 0xf 0xf,
    path 12 0 1 0 0xf 0xf,
    paths 0 0 1 2 3 0 0xb 0xc,
    path 10 0 2 0 0xf 0xf,
    paths 0 0 2 1 3 0 7 0xc,
    path 6 0 3 0 0xb 0xb,
    paths 0 0 3 1 2 3 2 9,
    tour 4 0 0xf 0xf]

def d5_00000 := vacant 5

def d5_00112 : Block :=
  reference 5 112 1 [
    path 0 3 4 0 0 1,
    path 0 2 3 0 1 0,
    path 16 2 3 0 1 0,
    path 0 2 4 0 0 1]

def d5_00123 : Block :=
  reference 5 123 1 [
    path 0 3 4 0 0 1,
    path 16 2 3 0 0 1,
    path 0 2 4 0 1 0,
    path 8 2 4 0 1 0]

def d5_00222 : Block :=
  reference 5 222 1 [
    path 0 3 4 0 1 0,
    path 4 3 4 0 1 0,
    path 0 2 3 0 1 0,
    path 16 2 3 0 1 0,
    path 0 2 4 0 1 0,
    path 8 2 4 0 1 0]

def d5_00233 : Block :=
  reference 5 233 1 [
    path 0 3 4 0 1 0,
    path 4 3 4 0 0 1,
    path 16 2 3 0 1 1,
    path 8 2 4 0 1 1]

def d5_01111 : Block :=
  reference 5 1111 5 [
    path 0 3 4 1 0x1e 0x10,
    path 0 2 3 5 0x16 0x18,
    path 0 2 4 5 0x16 0x18,
    path 0 1 2 1 0x16 0x10,
    paths 0 1 2 3 4 2 8 0x10,
    path 0 1 3 5 0x16 0x18,
    paths 0 1 3 2 4 2 0x14 0x10,
    path 0 1 4 5 6 8,
    paths 0 1 4 2 3 2 4 0]

def d5_01113 : Block :=
  reference 5 1113 6 [
    path 0 3 4 0 0x3f 0x38,
    path 16 2 3 2 0x2b 0x3c,
    path 0 2 4 2 0x3b 0x3c,
    path 16 1 2 0 0x3b 0x38,
    paths 0 1 2 3 4 1 0x14 0x38,
    path 16 1 3 2 0x1b 0x1c,
    paths 0 1 3 2 4 1 0x1a 0x18,
    path 0 1 4 2 0x23 0x24,
    paths 0 1 4 2 3 1 0x32 0x20]

def d5_01122 : Block :=
  reference 5 1122 45 [
    path 0 3 4 2 0x1fffdfff7f87 0x1fffdffffff8,
    path 0 2 3 0x93 0x18c1ac5963ec 0x1fff7fbffc00,
    path 16 2 3 0x93 0x1a81fa5973ec 0x1beebfffec00,
    path 0 2 4 0x91 0x1ff9dfe76cfe 0x1fffdfa7ff00,
    path 8 2 4 0x83 0x1ea9bfe57ffc 0x1ffa7fe7ec00,
    path 0 1 2 3 0x1cb03e4d0370 0x1fecbe1f8000,
    path 16 1 2 0x13 0x14b06800a3e8 0x1f7f685f7400,
    path 8 1 2 0x13 0x1411920922c8 0x12c732ffb800,
    path 24 1 2 0x12 0x1c8300020180 0xf54debd6c00,
    paths 0 1 2 3 4 0xc2 0xee910e05f8c 0x1a7fd0a36800,
    path 0 1 3 0x91 0x1774b6a400fe 0x177ef7e60f00,
    path 16 1 3 0x83 0x1df17ea173bc 0x1fff7fa7fc40,
    paths 0 1 3 2 4 0x51 0x10bbff9961e8 0xfeb3fddfc00,
    path 0 1 4 0x93 0xc985fb90fec 0xf9e5ff98c00,
    path 8 1 4 0x93 0x14f9e3393eac 0x15ffe73fbd40,
    paths 0 1 4 2 3 0x51 0x1f34af2720fa 0x1ff5ff67bf00]

def d5_01124 : Block :=
  reference 5 1124 3 [
    path 16 2 3 4 2 7,
    path 16 1 2 4 6 1,
    path 24 1 2 0 5 2,
    path 16 1 3 4 3 7]

def d5_01133 : Block :=
  reference 5 1133 14 [
    path 0 3 4 0xa2 0x3c0b 0x3db4,
    path 16 2 3 0x21 0x3e71 0x3fde,
    path 8 2 4 0x81 0x3f59 0x3ffe,
    path 24 1 2 2 0x2dc3 0x2fe4,
    paths 0 1 2 3 4 2 0x2a34 0x2d88,
    path 16 1 3 0x81 0x3f51 0x3ffe,
    paths 0 1 3 2 4 0x22 0x2627 0x3fc0,
    path 8 1 4 0x23 0x1279 0x13de,
    paths 0 1 4 2 3 0x20 0x1247 0x3240]

def d5_01223 : Block :=
  reference 5 1223 80 [
    path 0 3 4 0x402506 0xfffe2ffdf1068b4237fd 0xffefffffffffbcbe0800,
    path 4 3 4 0x401606 0xbff3fd79ff0fef43c76f 0xbff3ff7fffffffbff890,
    path 16 2 3 0x2408 0xffffffffbffffff7dae4 0xffffffffbfffffffffff,
    path 0 2 4 0x2504 0xbff3ef9fbfc7bdb43f3f 0xbff3ff9fbfc7befc08c0,
    path 8 2 4 0x40160c 0xdf8eff79efffffe4efaf 0xdf9fff7fefffffbcf850,
    path 16 1 2 0x403104 0xfbec7fe93efd74c7bff7 0xffeefffabefd7f8fc808,
    path 24 1 2 0x260e 0xeefd2aad5b4fd6c7fbf5 0xeff97beedb7fbcbf8800,
    paths 0 1 2 3 4 0x3410 0xbfffe2beeb0bbef18757 0xfb7feffeff1fdffdf8e0,
    path 16 1 3 0x40110e 0xcffbfbd9debd5e21b35f 0xeffffbfbdefd7ff5cce0,
    path 20 1 3 0x2606 0xdcee7e8df7a5fa01f7bd 0xfdeefffdfffd9cfd8840,
    paths 0 1 3 2 4 0x401012 0xeeb53db5f7f9c6c2a7d5 0xfcffbde5f7fce1aed808,
    path 0 1 4 0x220a 0x561f4f306e00076035f0 0x7fffefebfe7c043a0000,
    path 8 1 4 0x3002 0x6af652941f208440b7fd 0x6bebf2dfdfbed73ec000,
    path 4 1 4 0x40140a 0x6024db56109e208b375 0x3760ddee7179e933c800,
    path 12 1 4 0x40040a 0x70ff04011001401001e4 0x7aff945236bbb8278800,
    paths 0 1 4 2 3 0x51c 0x77dfdced1cfe590569af 0xf7fdd7ff9dfffe158200]

def d5_01234 : Block :=
  reference 5 1234 5 [
    path 16 2 3 0 0x1f 0x1f,
    path 24 1 2 8 7 0x1f,
    path 16 1 3 0xa 0x12 0x1d,
    path 20 1 3 0xe 0x1c 0x13]

def d5_01333 : Block :=
  reference 5 1333 7 [
    path 4 3 4 0 0x6c 0x7f,
    path 16 2 3 0 0x7e 0x7f,
    path 8 2 4 0 0x5a 0x5b,
    path 24 1 2 0 0x3e 0x7f,
    paths 0 1 2 3 4 2 0x21 0x2c,
    path 20 1 3 0 0x7e 0x7f,
    paths 0 1 3 2 4 2 0x59 0x7a,
    path 12 1 4 0 0x76 0x77,
    paths 0 1 4 2 3 2 0x75 0x76]

def d5_02222 : Block :=
  reference 5 2222 18 [
    path 0 3 4 6 0x120c8 0x3d010,
    path 4 3 4 6 0x8ec9 0x37f30,
    path 0 2 3 2 0x3104c 0x3b090,
    path 16 2 3 2 0x25ecd 0x3ff30,
    path 0 2 4 2 0x21004 0x2b008,
    path 8 2 4 0 0x3bf0f 0x3bfe0,
    path 2 3 4 0xc 0x37fcf 0x3ff30,
    path 6 3 4 2 0x2b9ec 0x3d610,
    path 2 2 3 8 0x37f4f 0x3ffb0,
    path 18 2 3 6 0x2be8 0x1a610,
    path 2 2 4 0 0x5f0f 0xff20,
    path 10 2 4 0 0x3a62c 0x34ec0,
    path 0 1 2 2 0x3108c 0x3b0d0,
    path 16 1 2 2 0x15e0d 0x1fff0,
    path 8 1 2 8 0x2bf0f 0x2bff0,
    path 24 1 2 6 0x38928 0x3e0d0,
    paths 0 1 2 3 4 4 0x37d0f 0x3ff68,
    path 0 1 3 0 0x200e 0xf0c0,
    path 16 1 3 0 0x37f0f 0x3ffe0,
    path 4 1 3 0 0x18f0f 0x1ffe0,
    path 20 1 3 0 0x2962e 0x2f680,
    paths 0 1 3 2 4 0 0x3ffd7 0x3fef0,
    path 0 1 4 6 0x34008 0x360d0,
    path 8 1 4 0xc 0xff8f 0x2fff0,
    path 4 1 4 6 0x34e09 0x3cff0,
    path 12 1 4 2 0x17b2c 0x3f2d0,
    paths 0 1 4 2 3 4 0x3bf8f 0x3ffe8]

def d5_02224 : Block :=
  reference 5 2224 4 [
    path 16 2 3 4 1 0xf,
    path 18 2 3 0 2 0xf,
    path 16 1 2 4 9 0xf,
    path 24 1 2 0 0xa 0xf,
    path 16 1 3 0 0xd 0xf,
    path 20 1 3 0 0xa 0xf]

def d5_02233 : Block :=
  reference 5 2233 44 [
    path 0 3 4 0x2010 0xa885120fdac 0xbffbf600200,
    path 4 3 4 0x2010 0xa404093fdad 0xbffbffb0242,
    path 16 2 3 0x411 0xffcb9fb7c33 0xfffffffdbce,
    path 8 2 4 1 0xffff702ffa3 0xffff706fffe,
    path 2 3 4 0x400 0x968dbb1d98d 0x97b9ff13670,
    path 6 3 4 0x1410 0x1a0c002c91d 0x9a39f6b3622,
    path 18 2 3 0x809 0xffce37b372b 0xffffffffcf6,
    path 10 2 4 0x811 0xe1f3993f7b3 0xe1f7f97ffee,
    path 24 1 2 0 0xff7ffffffff 0xff7ffffffff,
    paths 0 1 2 3 4 0x35 0x9d4ee88b5df 0xff6ff9bb6a0,
    path 16 1 3 0x2015 0xff3f99ddf01 0xff7f99ffffe,
    path 20 1 3 0x2811 0xffbff1f5701 0xfffff9ffffe,
    paths 0 1 3 2 4 0x203c 0xefc9ff75ebd 0xffdfff7f942,
    path 8 1 4 5 0x774e666ffa1 0x777ee66fffe,
    path 12 1 4 0xc19 0xfbcf3fff399 0xfbfffffffe6,
    paths 0 1 4 2 3 0x34 0x76f539f4f95 0xfefb79d6f6a]

def d5_02334 : Block :=
  reference 5 2334 3 [
    path 16 2 3 5 4 3,
    path 18 2 3 0 5 7,
    path 24 1 2 0 7 7,
    path 20 1 3 0 7 7]

def d5_03333 : Block :=
  reference 5 3333 4 [
    path 6 3 4 0 7 0xf,
    path 18 2 3 0 0xf 0xf,
    path 10 2 4 0 0xf 0xf,
    path 24 1 2 0 0xf 0xf,
    paths 0 1 2 3 4 0 0xb 0xc,
    path 20 1 3 0 0xf 0xf,
    paths 0 1 3 2 4 0 7 0xc,
    path 12 1 4 0 0xb 0xb,
    paths 0 1 4 2 3 3 2 9]

def d5_11123 : Block :=
  reference 5 11123 8 [
    path 16 2 3 0 0xfe 0xff,
    path 8 2 4 0 0xd1 0xfa,
    path 16 1 2 0 0xfe 0xff,
    path 24 1 2 0 0xad 0xfe,
    path 16 1 3 0 0xfa 0xfb,
    paths 0 1 3 2 4 0 0x7e 0xff,
    path 8 1 4 0 0xfa 0xfb,
    paths 0 1 4 2 3 0 0xf9 0xfa,
    path 16 0 1 0 0x94 0x94,
    path 24 0 1 0 0x5e 0x5e,
    paths 0 0 1 3 4 0 0x4a 0x4b,
    paths 16 0 1 2 3 0 0x63 0x6a,
    paths 0 0 1 2 4 0 0x4a 0x4b,
    paths 8 0 1 2 4 0 2 0xb0,
    path 16 0 2 0 0x2a 0x2b,
    path 24 0 2 0 0xf9 0xfa,
    paths 0 0 2 3 4 0 0x94 0x94,
    paths 16 0 2 1 3 0 0xdc 0xde,
    paths 0 0 2 1 4 0 0x90 0x94,
    paths 8 0 2 1 4 0 2 0x1c,
    path 16 0 3 0 0xbe 0xbf,
    paths 0 0 3 2 4 0 0x6a 0x6b,
    paths 16 0 3 1 2 0 0x98 0x9a,
    paths 0 0 3 1 4 0 0x10 0x10,
    path 8 0 4 0 0x7a 0x7b,
    paths 0 0 4 2 3 0 0x29 0x2a,
    paths 8 0 4 1 2 0 2 0x48,
    paths 0 0 4 1 3 0 0x84 0x94]

def d5_11134 : Block :=
  reference 5 11134 3 [
    path 16 2 3 0 5 6,
    path 24 1 2 0 7 7,
    path 16 1 3 0 6 7,
    path 24 0 1 0 6 6,
    paths 16 0 1 2 3 0 2 7,
    path 24 0 2 0 7 7,
    paths 16 0 2 1 3 0 6 4,
    path 16 0 3 0 2 3,
    paths 16 0 3 1 2 0 2 0]

def d5_11222 : Block :=
  reference 5 11222 23 [
    path 4 3 4 0x20 0x6ff7d5 0x6ffffe,
    path 16 2 3 0x20 0x6bf7d1 0x6bfffa,
    path 8 2 4 0 0x63ffa1 0x63ffa2,
    path 16 1 2 1 0x7784aa 0x7fff50,
    path 8 1 2 0x21 0x77ff22 0x77f780,
    path 24 1 2 0 0x21eb0a 0x69f350,
    paths 0 1 2 3 4 0x21 0x49f372 0x49fbd8,
    path 16 1 3 0x21 0x79e772 0x79ffd8,
    path 4 1 3 0x21 0x4ff376 0x4ffbdc,
    path 20 1 3 0 0x578006 0x77f704,
    paths 0 1 3 2 4 1 0x77fea2 0x77f700,
    path 8 1 4 0x21 0x71ff22 0x71f780,
    path 4 1 4 1 0x4ff2ea 0x4ffb50,
    path 12 1 4 0 0x7c0f4a 0x7c0750,
    paths 0 1 4 2 3 0x21 0x7e6776 0x7fffdc,
    path 16 0 1 0x21 0x666722 0x66ff80,
    path 8 0 1 1 0x67b822 0x67b000,
    paths 0 0 1 3 4 0 0x80050 0x180058,
    path 4 0 1 0x21 0x43f322 0x47fb84,
    path 20 0 1 0 0 0x80054,
    path 12 0 1 0 0 4,
    path 28 0 1 0 0x8000 0xaf754,
    paths 4 0 1 3 4 2 0x46a660 0x56b750,
    paths 0 0 1 2 3 0 0x180050 0x180058,
    paths 16 0 1 2 3 2 0x127060 0x73f150,
    paths 0 0 1 2 4 0 0x180048 0x180050,
    paths 8 0 1 2 4 2 0x38cec8 0x38d750,
    path 16 0 2 0x21 0x3ef76a 0x3ef7d0,
    path 8 0 2 1 0x740022 0x740800,
    path 24 0 2 0 0x9f2e8 0x9f750,
    paths 0 0 2 3 4 0x21 0x63f772 0x63ffd8,
    paths 0 0 2 1 3 0x21 0x67ff22 0x67f780,
    paths 16 0 2 1 3 2 0x2c1a20 0x2ea310,
    paths 0 0 2 1 4 0x21 0x65e726 0x67ff84,
    paths 8 0 2 1 4 2 0x7b024 0x67b004,
    path 16 0 3 0x21 0x7af772 0x7affd8,
    path 4 0 3 0x21 0x640772 0x640fd8,
    path 20 0 3 0 0x17b000 0x17b020,
    paths 0 0 3 2 4 1 0x37b026 0x37b004,
    paths 0 0 3 1 2 1 0x47b026 0x47b804,
    paths 16 0 3 1 2 2 0x4417c4 0x44c754,
    paths 0 0 3 1 4 1 0x678026 0x67b804,
    paths 4 0 3 1 4 2 0x9f380 0x6bf310,
    path 8 0 4 1 0x73b022 0x73b800,
    path 4 0 4 0x21 0x27f72e 0x27f7d4,
    path 12 0 4 0 0x1404ac 0x140754,
    paths 0 0 4 2 3 0x21 0x7c0772 0x7c0fd8,
    paths 0 0 4 1 2 0x21 0x46f322 0x46fb80,
    paths 8 0 4 1 2 2 0x452020 0x453000,
    paths 0 0 4 1 3 0x21 0x66ff22 0x66f780,
    paths 4 0 4 1 3 2 0x212a60 0x213350]

def d5_11224 : Block :=
  reference 5 11224 24 [
    path 16 2 3 4 0xfffff8 0xffffff,
    path 16 1 2 0 0xf7950f 0xffebf0,
    path 24 1 2 0xc 0xbdd907 0xfffff8,
    path 16 1 3 4 0xfffabd 0xffeeb2,
    path 20 1 3 0xc 0xbffad5 0xfffefa,
    path 16 0 1 4 0x8e588d 0x8e4de0,
    path 24 0 1 8 0x55800d 0xf591e0,
    path 20 0 1 0xc 0xd8c80d 0xd8fff0,
    path 28 0 1 0 0x20 0x2febd0,
    paths 16 0 1 2 3 1 0xe93254 0xb9aa72,
    path 16 0 2 0xc 0xa6acf 0xa7ef0,
    path 24 0 2 0 0xffe60a 0xffeaf5,
    paths 16 0 2 1 3 0xd 0xffe941 0xfffddc,
    path 16 0 3 0xc 0x8e6b5d 0x8e7f52,
    path 20 0 3 0 0xd1cb1c 0xd3cff7,
    paths 16 0 3 1 2 9 0xd6cea5 0xdedaf8]

def d5_11233 : Block :=
  reference 5 11233 123 [
    path 4 3 4 4 0x79bd637e3ef561f8eeffe3e03060c8d 0x79bd637e3fff61fcfffff3ec7060ef0,
    path 16 2 3 0x41 0x7fffbffffffdfffeeefffbffff7cea3 0x7fffbfffffffffffffffffffff7fffc,
    path 8 2 4 5 0x7fff1fdffffff7e2ffffcbffce1f0e3 0x7fff1fdffffff7e3ffffcfffce1f1f4,
    path 24 1 2 0x40 0x6fd6fffffffffedffffffffbbfeefc5 0x7ffffffffffffffffffffffffffffba,
    paths 0 1 2 3 4 4 0x77efb8ffb570fbfcacb0f37b106e215 0x7fffbbffbafffbfcfffe33b7707fee8,
    path 16 1 3 4 0x77efbbffb6f0fffdf8b0f6fb36ece17 0x7fffbdfffbffffffffff3fb7f8fffe8,
    path 20 1 3 0x200000005 0x6fd37fe5bf4cfb752cdfd5ff66cc8fa 0x7ffe7fbffffffedfffffffdbb8fff80,
    paths 0 1 3 2 4 0x600000045 0x4981465e4e1864a3040f8deccd00032 0x79bd465e7b1965c3ecebcf808f00180,
    path 8 1 4 4 0x7def165fb658f7e3eee84ffb0210017 0x7dff165ffb5bf7e3ffef8fb7cc131e0,
    path 12 1 4 0x200000045 0x47d3ff3b3fbc7fffbcfffffe7228ab2 0x4fd6ff7b7fbf7edfffffffdabc7bf88,
    paths 0 1 4 2 3 0x600000041 0x71a127347ee0644db8bb36ecf8e0c7e 0x79bd257e7bff65fffff7ff80bee0f80,
    path 24 0 1 0x40 0x7fedf7ffdcfffdc0ffb3c7f5a17bcc5 0x7ffff7ffdcffffe2ffffcfffe77fdb0,
    paths 0 0 1 3 4 0 0x1a000038000600202 0x4000001a00003c008080308,
    path 28 0 1 0x44 0x67c7fc817a0c1418934e36a09173200 0x3e78ffd77af0fcdafefaffd3977ef80,
    paths 4 0 1 3 4 0x2c0000004 0x3183a0063500c3e24410c9200600632 0x503fe3467a0cf046965a2f80a0e0180,
    paths 16 0 1 2 3 0x4c0000041 0x4e3ceb3dfa18fc1e2aeaaa2cdcc0baa 0x3fdffefdff1bff9f6fe6fed39edaf00,
    paths 8 0 1 2 4 0x4c0000041 0x77e31ffbeae43c1ab806383c4c8d3e6 0x7fe31dbbfff73ffbfbf27fd00e8e308,
    path 24 0 2 0 0x7fffffffb3fffff7ffffffffeefffe0 0x7fffffffb3fffff7ffffffffeefffff,
    paths 0 0 2 3 4 5 0x69b0031035fc006c3bec32044100240 0x7998031035ff004c3bec32480100208,
    paths 16 0 2 1 3 0x6c0000041 0x5b6ffde6fee5f7d099b6f394e162194 0x7fefffe7fffefff0ffff7ff8a36f6a0,
    paths 8 0 2 1 4 0x6c0000041 0x7dffffa77eaaffc0a7aac397957ad94 0x7ffffee7fffdff62f7efc7eb9768ca0,
    path 16 0 3 0x200000041 0x7bf20fdfffec80d73ff7ff744382276 0x7bfe0fdfffef82f73ff7ffdb8d9f388,
    path 20 0 3 0 0x77affbfee9f3ffcfcca87fb433e0c7f 0x7fbffafeebffffefdfffbffffdfffa0,
    paths 0 0 3 2 4 0x600000045 0x2e7a93b34b109821150b85eff86fc32 0x3e7e9affce1e9a81c61bcf93be7cd80,
    paths 16 0 3 1 2 0x680000004 0x77f3ffdbff5fbbe8fe57911fb43dd95 0x7fffffffffffbfeafffbd5f7f67fee0,
    paths 0 0 3 1 4 0x600000045 0x276a9fb32eb098202b1300ef707fc30 0x3f7e9dffabbe9a80fc1bc393306cc80,
    paths 4 0 3 1 4 0xc0000041 0x7cf3d3fbb0483c007bec022f401f664 0x7ff3fabbb55b3ff0abec3253002c800,
    path 8 0 4 0x200000045 0x2b7a0f936fbc80213e1bc767461d032 0x3b7e0fdfefbe82813f1bcfdb880e180,
    path 12 0 4 0 0x77aff1fef953ffedfbf4f6b7567fe33 0x7fbff9fefb5fffedfbff3fff986cfec,
    paths 0 0 4 2 3 0x600000041 0x77e259dffbe490d7b8b31efccc9307e 0x7ffe59dffee792f7fbf7ff938e9f380,
    paths 8 0 4 1 2 0x680000044 0x76fff4fdff7fffe07e39831fa0599d1 0x77fffffdffffffc0ff7dcff7e27fca0,
    paths 0 0 4 1 3 0x600000041 0x7da2565ebe4890c086e383fc4010074 0x7dfe565fbb4b92e0ffe7c3930113080,
    paths 4 0 4 1 3 0xc0000041 0x436c6b3d30b4fc4078a8023c4000620 0x3fcff97d35b7ffc839a41252115b800]

def d5_11244 : Block :=
  reference 5 11244 3 [
    path 24 1 2 0 3 7,
    path 24 0 1 0 6 7,
    path 28 0 1 0 6 5,
    path 24 0 2 0 7 7]

def d5_11334 : Block :=
  reference 5 11334 20 [
    path 16 2 3 9 0x91cec 0xf9ff3,
    path 24 1 2 1 0xfff1e 0xfffff,
    path 20 1 3 0 0xfffff 0xfffff,
    path 28 0 1 8 0x95df9 0xb7ff3,
    paths 16 0 1 2 3 0x210 0xc25af 0x995c4,
    path 24 0 2 0 0xfffbf 0xfffff,
    paths 16 0 2 1 3 0x210 0x731a1 0xf7eda,
    path 20 0 3 1 0x6fffe 0x6ffff,
    paths 16 0 3 1 2 0x210 0x66920 0x66a7b]

def d5_12223 : Block :=
  reference 5 12223 251 [
    path 4 3 4 0x1300200000000043 0x7fe87d7f697fbfff1dcdc4fcc6efd7df81edffc3f38304f1b1ffcd1a13981bc 0x7fffffffffffbfffefffffff7fffffdfdffbfffffffffb3ece65baefecbfe00,
    path 16 2 3 2 0x7fffffffffbfd8fffff7ffffffffd7afbfff2247ff9ffe91fd7fbac01a7c50b 0x7fffffffffbfd8fffff7ffffffffffafffff2247ffffffd1ffffffc07f7e7d0,
    path 8 2 4 0x200000000020 0x1e680f4f487f832f084dc53c0e99f04000e8fff3c3e3003c8002002f0001034 0x1e680f4f48ff832f085dcd3c0e99f0400ae8fffbcfe3803ec000003f8001c00,
    path 2 3 4 0x108000000000061 0x17808082400400f0022203110000000010ddbc30185fae3f80452000010ee 0x17808096400400f0223203910000001414ddbc301c7fef2f1802300001b00,
    path 6 3 4 0x200000000000 0x7fffffffffbffb7ffdffb67fd3ffffbdf7f923fe839e1eff0dfdca1a1398427 0x7ffffffffffffb7fffffff7ffffffffdffff23ff8ffffefffdffffefecbfdd0,
    path 18 2 3 0x1300000000000060 0x7ffffffbfbffffabffffffaffffffffffffb7ffeff9ffffecffffae01a79e43 0x7ffffffbffffffabffffffafffffffffffff7ffffffffffffffffff07f7ffbc,
    path 2 2 4 0x1300000000000060 0x17808096400000e022320391000800141001bc001c7fee0f800220000106f 0x17808096400000f022320391000800141401bc001c7fef3f9847300001b80,
    path 10 2 4 0x1300200000000000 0x1c7b1fcbdeff9d33f05ff52f1f99f94fd6f8ffdfa3fe7ff60f80010f000144f 0x1c7f9fcbdeff9d33f07fff2f9f99f94fdefcffdfaffffff7ff9a460f8001fb0,
    path 16 1 2 0x8000000000002 0x5fffcfffffbfd8a7fbf3ffffffdddba3ffff2246ff9fffd1ff7fbac07e58703 0x5fffcfffffbfd8a7fbf3ffffffddfba3ffff2246ff9fffd1ffffffc07f7e7d8,
    path 24 1 2 0x1018000000000060 0x7edfffdffdffffffffffffafbffffffffffbfffdf3fffffefe6ffae7fc59e53 0x7edfffdfffffffffffffffafbffffffffffffffffffffffffffffff7ff7ffbc,
    paths 0 1 2 3 4 0x200000000022 0x1e1f9fc3fe5f9b1afe3bff0bff88d7cd9e37217cc05fdfffef9a32efff0113f 0x1e1f9fc3fedf9b1bfe3bff0fff98ffcdde3f21fdcc7fffffff9877ffff01fc0,
    path 16 1 3 2 0x1e1f8fc3fe9f980bfe33ff0fff98d78bde3f2045fc7fffd1ff9a32c07f0050b 0x1e1f8fc3fe9f980bfe33ff0fff98ff8bde3f2045fc7fffd1ff9a77c07f007d0,
    path 20 1 3 0x108000000000000 0x7fffffffdffffffffbffffffbfffffffffff7ffefb9fffffef7ffaf7ccb7f31 0x7fffffffdffffffffbffffffbfffffffffff7ffffffffffffffffff7ffb7ffe,
    paths 0 1 3 2 4 0x100200000000041 0x75fffabfcb7fe5f3f1dbefff1167c0702bf8fff8fb8fc47ff0e7cd1f807e0fe 0x75fffabfdfffe5f3f1fbffff9177e0703ffcfffeff9bffbfef7d8a2f807ff00,
    path 8 1 4 0x200000000020 0x14080a03485f81030019cd0c0000c0400a28fdf9c803803ec002002f8001034 0x14080a0348df81030019cd0c0010e0400a28fdf9cc63803ec000003f8001c00,
    path 4 1 4 0x108200000000042 0x3fffbfffff7fbb77fbfbffff7fabdbd59fff23fec39fffffef7fbadfde3c13f 0x3fffbfffffffbb77fbfbffffffbbfbd5dfff23fecf9ffffffffdffefff3ffc0,
    path 12 1 4 0x318000000000040 0x7f7f7fedfdfffffdefffff77bfffffffdfdbcec7237f7fd18e6df9d05c3846f 0x7f7fffedfffffffdffffff77bfffffffdfdfceff237f7fdfbff7fee07f3ff90,
    paths 0 1 4 2 3 0x318000000000063 0x1e680f4d68ff9c2dde51cd36ee99d78bcadfdef733ff1b1dbf9a75e06c815ac 0x1e7f8fcdfeff9c2dee73ff377f99ff8bdedbdfff33f7fffece0232f07f81e10,
    path 16 0 1 0x1018000000000043 0x5ff84f7ff9bf58af0df3ffff7eddd5a8ffff2207cbf41b11bffffdc00c18588 0x5fffcf7fffbf58af0df3fffffeddfda8fffb2207fffc1fd0ce67bac01f7e610,
    path 24 0 1 0x1018200000000043 0x7eda7ddeb97ffffeffcdbca85067d6fffffff35dc3f39b37fff7fdcb8c181bc 0x7edbffdefffffffefffdfca851fffefffffbff5eff9f9ff6ce6dbacb9f7fe00,
    paths 0 0 1 3 4 0x22 0x1790809640031070223201910000461404dc803008602d3d180220000112f 0x1790809640031070223201910008461404dc803008602f3f9847306001bc0,
    path 20 0 1 0x100200000000063 0x3bb83ef4e960bf5869fc4d936ea31fdf4a377df8e01bfa3fef8e736fe8a3134 0x3bbebff4ffe0a75c61fc4dd3efbb37df2ff37ffbfffffeffffe5ba7f9bfdf80,
    path 28 0 1 0x200000000000042 0x6170702f213fc6bfe740047d0067d0298060e8c3c163601edf3d00206087480 0x6177f02fa73fe6fff7e2267d1167d03fb5e8eec3ff8f449fefe58a2012f9f00,
    paths 4 0 1 3 4 0x2210040000000186 0x5ff660df79e0f7beeececbfbf047d17bb5f7ab5bfb1717d6977b82236c23738 0x67ee7fffffe0fffff7ffcfff70c7f17ffbfbaf7fffb75b95e665b803ee11e00,
    paths 16 0 1 2 3 0x8200000000022 0x67ffffffae3f7efff7e335fff1260ffffefeecc4f99f1ecd3d7ffae07a357bf 0x7ff7f3fffebf7ffffff337fff13e1fffbcfeecc5fddfffcf7ffdfff07b37fc0,
    paths 0 0 1 2 4 0x100000000000041 0x1790809440071070223200910000461400dc80300840213080451060000ee 0x1790809640071070223201110008461404dc803008602f2f1802200001b00,
    paths 8 0 1 2 4 0x3300000000001007 0x187d1ccf503f8f3f187ffe3d9f99d08f9444277af34b001bb19a053660015d8 0x1e7f9fcf947f9f3f686ffe3d9f99f8cfde40637bf76b6018ce0042268000e00,
    path 16 0 2 0x8200000000041 0x6bf7f5bff43f18ddfc6776feb166958e95f9020507981f811fe3cd0053200da 0x6bfff5fffebf18ddf4777fff71ee9d8edfff2207fbfc1fd1ef79bac06c26700,
    path 24 0 2 0x1018000000000023 0x79fd74bf713ff6dedbab36ffd567d67d95fcc83ccf5b1f0fbfdf9d2a53115fc 0x7bf7fbbfb5bfffdee7af37ffdffffeffddfbec7fff7f9fdece45fafbec37e00,
    paths 0 0 2 3 4 0x200000000022 0x7fffffff9760c37ef9e6f75b9ff710663474fdfef057ffffff9e0220406313f 0x7fffffffdfe0c3fef9f7fffb9fff38663ff4fffffff7fffffffdcf30607dfc0,
    path 18 0 2 0x300200000000063 0x7ff07ebfe17f7f2f0c7d84d72067ddfee1cd5e802f8064ed0c2fc3203311034 0x7ff6ffffffff672f0c7dcdd7e1fff5feaffb7e87f3fc7b3fffa5b2f04c37f80,
    path 26 0 2 0x200000000000042 0x7ff87c3f21bf7cffe3c004084078160b2000d1808c2474e110fe100a3300080 0x67fff33fe73fe4fffff3e7085fe0178b3e33fddff85bdb37ef6432cbcc25f00,
    paths 2 0 2 3 4 0x1000240000000086 0x7dfe7dfb1160bf92619fc3a99e67115f7424a840f00b801ff7de82000047238 0x7dee7ffb9fe0ffb271efcba91eff317f7be0ae43ffebc03eef6588206079f00,
    paths 16 0 2 1 3 0x240000000142 0x7ffffffff975fffffffffeff7ffff8ffffffffdef7ff9f77ffe58a0f8c7c6ed 0x7ffffffffbf5ffffeffffefffffff8fffffbffdffffffff6ffffff0fae7ff90,
    paths 0 0 2 1 4 0x318000000000063 0x5ff84f7ff9e0dcae0ff3ff7b7edd17a97ff7ffffff779b3ffffe75e010e75ac 0x5fffcf7fffe0dcae0ff3fffbfedd3fa97ff3fffffff7fffece67baf013d9e10,
    paths 8 0 2 1 4 0x318200000000047 0x66fa7fdeb91abf7ff6c135bc7067c797feff051731d09b2f7f96f58308e75b8 0x7ef3f3deff9afefffff135bc717fcfbfbdfb5b1cbb96fffece6dbaa39bd9e00,
    path 16 0 3 0x200000000002 0x7fffffff973f40fef9e6f7f79ff7502635dc02062fdc1fc12fff8a00603c11b 0x7fffffffdfbf40fef9f7ffff9fff78263ffc2207f3fc1fd1fffdcf00607e7c0,
    path 20 0 3 0x318000000000063 0x79ec743f612bb69dffeb24bbe467965ba1feccbcff131b0fbfee352f1b275bc 0x7be5fbbf37bfbfddf7ef37ffffffbedffdfbeefffff7ffdece75fafffe59e00,
    paths 0 0 3 2 4 0x200000000000 0xa60050e607f9f050a45443c200097c980eaf378cbe3803ec00200101180034 0xa68054e68ff9f0d06554d3c608897c9caebff7bcf83803ec00030e01e81c00,
    path 18 0 3 0x1300200000000003 0x7dfafdfb817f7fa101ffe3a81e67d17ee1ccde82bf88002131ffcd0040381fc 0x7dfffffb9bff7fa301cffba81ffff97effe8fe83f3e86036ce658a00607fe00,
    path 22 0 3 0 0x7fe87c3f21a3da7ee7c00457607fd626001201302c1e16ed2d87322f1b27100 0x67e8733f613fe27fefd1c5576ee7d7b78bfb237febd3ffbfffe5baeffe59f80,
    paths 2 0 3 2 4 0x1002400000010c5 0x1e601e8ef03f9f3fba5fb6172001d787e0faeec1e3e7845ec09a47301181390 0x1e779fce78ff873fee7fff17e199ffcfbefbfec6ef9bbfbffc0032e01e80c00,
    paths 16 0 3 1 2 0x240000000122 0x7ffe7fff79fffffde7decffffec7f7ffffff3b7bffe3c33fef7db8eb9d916ac 0x7fee7fffffffffffffffcfff7edff7fffbfb7f7bfff7f3bfcfe7bafbdfb3f10,
    paths 0 0 3 1 4 0x20 0x1e680f4e68ff9c2f0e51cd3c6e99d789caebeb7bcfc3803ec00230e01e81424 0x1e680f4e68ff9c2f0e51cd3c6e99f789caebff7bcfe3803ec00230f01f81c10,
    paths 4 0 3 1 4 0x1082400000001c5 0x279fffefae1c7d7ef76135cb712607bf4a31dd952078dea66d03f7e608236f2 0x7ff7f3ffeebffefeffd335fbf13e1fbf1cf5dd9da9d2fefffffdbac6b935d00,
    path 8 0 4 0x200000000020 0x1e680f4e007f832e0844c53c0e91504000e83b7bc3a3803ec00200200001034 0x1e680f4e48ff832e0855cd3c0e9970400ae8ff7acfc3803ec00000300001c00,
    path 4 0 4 0x108200000000041 0x6bf7f58fd4609fd8fe67762a916617cf14b0fdfff813dfbeff82451023060fe 0x6bfff5fffee09fdcf6777ffb71ee1fcf5ff7fffdfff7ffffef79bae050a1f00,
    path 12 0 4 0x318000000000003 0x61f510b0111ce02dd1a232c3f161d0321414000530701f11bf98050233261c8 0x61f7f0bdb53fe0fde7a232f7f167de3615db020632147fd08e45fa87c890200,
    paths 0 0 4 2 3 0x1018000000000043 0x7fe87c7d413f20ffd18dc0f686e7d01601dc02060e141b013ffdcd056018188 0x7fffffff9f3f20ffe9aff2ff1ffff81615f82207f27c1fd08e658a0fe03e200,
    path 2 0 4 0x1300000000000063 0x1000009040040000223201100000001404dc803000000d3198452000011ac 0x1780009640040000223201900008001400dc803008602e0e0002300001a00,
    path 10 0 4 0x1300200000000043 0x1c7a1dca903f9833705df1281e01d10fd4ec2243f3e38011f19245000000198 0x1c7b9fca9ebf9833706df9281f99f90fdee82242ff8be010ce0802000000600,
    path 6 0 4 0x200000000000 0x7e607e0f4120f83eee5d84d0006717b960202042c00780d1c18200006326190 0x7fe07f7f69a0e03eee5dcdd360ff37b92bf32245cffb9c10f825b2c01090400,
    path 14 0 4 0 0x1800034001c86c001c004376000100ca0004083006c04f7018000027325980 0x61e0703d213fe6f1e7c004376061d60ca0db5ebc0110123e346430a78881c00,
    paths 2 0 4 2 3 0x1000400000000c5 0x79fff8fdc73f6f7171f4b47d1367f03ea1c85ab02d0860033d67cf0540193f2 0x7dfff7ffcfbf7e7371deb47d9fffd93ef7ec7fbbb16860352ffd8a2fe03fd00,
    paths 0 0 4 1 2 0x1018200000000003 0x3ff83fffe93f387feddbedfeefabd5988bdf02060fd81c0139fffdcf8c3c1d0 0x3fffbfff7fbf387ffddbedff6fbbfd98cbfb2207c3fc1cd0c865bacf9f3e400,
    paths 8 0 4 1 2 0x1018000000000047 0x7f70706ee9eff3f7dfceed7f4067d77f81bfbe54cf33123fb5f7fcc90c395b0 0x676f7f6e6fffffffe7dfef7fd1e7ff7fdbbbfedfef1f96fe8465b8e99f3fc00,
    paths 0 0 4 1 3 0x8200000000041 0x75fffabfcb3f60f1f1dbeff71167c0302bf8020507981f811fe7cd0f803e0da 0x75fffabfdfbf60f3f1fbffff9177e0303ffc2207fbfc1fd1ef7d8a0f807e700,
    paths 4 0 4 1 3 0x1080400000001c5 0x78681cf3f133efeeff9ffe3b6ef9168f204260e6ec577a3b9d1ff7f91a05690 0x7fffffff317ffffeefeffefbeff93eff7f6266eef777be7e8ee432e9db58c00]

def d5_12234 : Block :=
  reference 5 12234 97 [
    path 16 2 3 0x4006000051 0x1f6b85f03390b0317b60b492f 0x1bffffffffeef267041fcf6c0,
    path 18 2 3 0x61 0x1cdefe7ff3ffbfbffff034f13 0x1cdeffffffffffffffffcfcfc,
    path 24 1 2 0 0x1ffffffffffffffffffffffff 0x1ffffffffffffffffffffffff,
    path 16 1 3 0x14016000010 0x1cdfe1f9dffef0617179ea3fc 0x1cdffbfbdffef0774e1ffbfc3,
    path 20 1 3 0x10010000039 0x1fbe7fffff7ef3efb6fb08715 0x1fbe7fffff7ef3fffffffbfee,
    path 24 0 1 0xc010000070 0x1b7fffcc7dffffd7e81a3fb3e 0x1b7fffcffdfffffbbffebfecd,
    path 28 0 1 0x6000088 0x7fdd1ff3ae7bfd903fa2f776 0xefffffffab7bef5cc1dffec1,
    paths 16 0 1 2 3 0x8020000828 0xdfff7f92377aee2dded41717 0x1ffffffff3efbffffffde8f72,
    path 24 0 2 0x80040000a1 0xfffffcfd4bffff3eb9333b72 0xfffffcffcffffffffff6bfdf,
    path 26 0 2 0x6000010 0x1b71fffe15dd7df94be0b3f2c 0x1b73fffffdef7ef5841febfc3,
    paths 16 0 2 1 3 0x18020000861 0x1f8dcebf2d8e7386966ab5c9f 0x17f5ceb7fdde739ff4fbbe6ec,
    path 16 0 3 0x14006000049 0x1fbc6101212e00103b7333ab6 0x1fffe547f9fe32064405c4500,
    path 20 0 3 0x1c0100000e9 0xa59ff3400ae4096d99233abf 0xfffff77d6fe73cbb6e5cc540,
    path 18 0 3 0x8002000069 0x18093abe21100782d212333be 0x184fbefe69c18fbfbde5c4c00,
    path 22 0 3 0x10000018 0x17e08298009049004a1272787 0x17ec9e9dc7cfdef000058cc40,
    paths 16 0 3 1 2 0x8026000801 0x1ffb3e4cbef9ff7fcd12ab380 0x1ffffffffefbfff17b96fbcdd]

def d5_12333 : Block :=
  reference 5 12333 247 [
    path 4 3 4 0x1000100000000000000028010001e0 0x5f37fbfafffef7be725fa7e5777e874f98ef1b1ffac272f202bf7b6781795e 0x5dfffbfbffffffffffffb7fdfffffbccefdb87fffffd7ffe03ffc698febe80,
    path 16 2 3 0x10000000000000002801000192 0x5ef630fbfeffeffff25737fdffff834dadcc9dffff207ff803f8fe2fa8893e 0x5efe30fbfeffeffff2f737fdffffffcefff885ffff3f7ffc03f8c7d8ffcec0,
    path 8 2 4 0x152 0x40000078e066071062e00080000003c001f8019c000000000000008898009a 0x40000078e066071062e00080000003c001fc019c0000000000000098dc01c0,
    path 6 3 4 0x24000020000e0 0x7fddf7fdffdffe7fffdffdfef7ffffffb7feff0fc58279f3fda55b4d83d1d6 0x7fdff7ffffffff7fffffffffffffffffffdbfffffffd7ffffffffffffe3e2d,
    path 18 2 3 0x8000192 0x7fdffeffe7dfff7fffd7ffff7fffffffafdffd7feee07f7ffff6fe27a20916 0x7fdffeffe7ffff7ffff7fffffffffffffffbfdffffff7f7fffffffffffeeed,
    path 10 2 4 0x10000000000000400008000172 0xedff640fb77df3dffe6f0bfffffffff31fb4d1ff6c000017fbf2be3922912 0xedff640fb77df3dffe6f0bfffffffff37ff5d9fffc000017fff3bffde2ced,
    path 24 1 2 0 0x7ffff5ffffffeffffffffffffffffffffdfffffffe3ffffffff8bfff3f0dff 0x7ffff5ffffffefffffffffffffffffffffffffffff3ffffffff8ffffffcfff,
    paths 0 1 2 3 4 0x10000000000002582801000018 0x7ef630bfbe11c8e3f217323cf6017f4165989df00c3f000003f8fc3fa5cde4 0x7efe30ff5eb7cffff2f732bef7fffc8e766484fff73f00000120c7c0fbc3c2,
    path 20 1 3 2 0x7ffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffd 0x7ffffbffffffffffffffffffffffffffffffffffffffffff7fffffffffffff,
    paths 0 1 3 2 4 0xc00001000000000000000100200017a 0xb47cf40f81ebf2c72488562267c2c0f98421a93ef407bfe83d32b7ccc0880 0xfd7cf40fb2ffe3cffc885e3ffff53408fff030fffc07ffe83ff0200122c00,
    path 12 1 4 2 0x7ffffbffffffffffffffb7fffffffffffffffffff7ff7ffe8fffbfffffedfd 0x7ffffbffffffffffffffb7ffffffffffffffffffffff7ffe8fffffffffefff,
    paths 0 1 4 2 3 0x100010000000000000082801000032 0x7e37f2fde71657ba00b7aaa5077ff84f5033198fa9dd800170ff796f48f5cc 0x7cfff2ffe7b75fff8db7babd0ffeffcc6727857ffeff800173b7c690bf3a00,
    path 28 0 1 0x2000000 0x7f7fffffffeeffffffffffffffffbfecbfeff7ffffbf7fff77ffd6dbfebff0 0x7fffffffffffffffffffffffffffbffebfffffffffbf7fff7ffffffdffffce,
    paths 4 0 1 3 4 0xc81001000520 0x7ffffac5ffbeffffbfff7f7fffffe7ff7a63dd7a6a9deb55fb332676674e79 0x7fffbbffffffffffffff6ffffffffcaffe7fff6f3f9fbfe7fffbff77a3e884,
    paths 16 0 1 2 3 0x2083001000c20 0x7ffffebf3fffdbfe771fff7ffffffffff7cbfe61ee53cbbbe9f7076e4b675b 0x7ffffeffffffdeffff5ffffffffffffff7dffff5ff73cdbfffbf7f4d2fe8a4,
    paths 8 0 1 2 4 0x10000000000002c02002000140 0x3efec57eff71cfdb9db1e81fffff83df35b78c7b80008001fad815f9648d5b 0x7efed57efff1cfff9db1f99fffff83df37bf9dffcb008001fc003dffb9c0a4,
    path 24 0 2 0x10000000000002c02012000188 0x7fffe5bfffffefffffffe9dffe017ffffcefeffb860cdaffffd85161080c08 0x7ffff5bfffffeffffffff9dffe017fffffffffffcf1ffffffd20fbffdfc3f7,
    paths 0 0 2 3 4 0x100000000000004828010001ca 0x6ed630350277ef7fa211045d09fefc0d2d849df026002f4803783c37250434 0x6efe303d1a5feeffe2f1055ff9fefc8ebff8846ffd007ffc03b007c83bc800,
    path 26 0 2 0x10000000000000403001000028 0x7877fffefee6f1ff7afffffb6dfecb8e49feba53f84c9ff7fabf5f27042814 0x7dfffffefff6b9ffffffffeffffffffc7ff6e7dffb5ff3fbf7ffc6d8dbefc2,
    paths 2 0 2 3 4 0x100008000000000000402004000de2 0x1f32d2421a5e91bfbf11ee64f77d80beb807f173da002f4d02103d5d2c241d 0x3fb65e461b6eb1bffff7ff76effd80b9abfbec6fc3407f7e7c4d06a231c000,
    paths 16 0 2 1 3 0x100008000000000002882805000da0 0x1fefdfffffffff7fffbde7fffe7fffffcdbeaf7fd79d7fdf755537dc5e8b22 0x7ffbeffffffffffffffdffffffffffffcfffb7ffff9f7fff7fefdebb92e4dd,
    paths 8 0 2 1 4 0x1000180000000000000808010000c0 0x4d5ff0b8f3ee4d3defeeb5df39fefffcf9df7f0fa83f7f4c0cf8d95d4815e6 0x4ddff1b8fbffed3defeeb5dff9feffffe9ff678ffa3f7ffe0fb0e2aa9e1a19,
    path 20 0 3 0x2c0001200002a 0x7efffbfdfdffffd3fffffffffffffffffedbffbfff9fffff7d3f77c513e08a 0x7efffbfdfdffffd3ffffffffffffffffffffffffffbfffff7fffffffffeff5,
    paths 0 0 3 2 4 0x15a 0x4000c418008000104206a00200000080004a00900036000080008018cc0080 0x4000c420a0e005106766b002000003404182010c002800008000c000001200,
    path 22 0 3 0x1000000000000000000020020001b8 0x7321fffffceee7bc73eed7e3ffffffdccdd2631ceb5ffffd7af34be115c952 0x7ba9fffffdffa7bd7fffffffffffffccc9ffe7fffe7fffff77ffc698fbae80,
    paths 2 0 3 2 4 0x280280f000d52 0x4ecdde381b80cc1dcb16d00ff9cbac4d01c81490543600012150893bcc28ad 0x4ecbce38bbd1cc3ffff7e47dfbcfd3de4512010caea80001ffa3d200021200,
    paths 16 0 3 1 2 0x100008000000000000482004000c22 0x7f12355beafcb7ffdfffdfe66e0063faf9fd739f683f1ee2f610bf5dee1706 0x7fb7f5ffffeeb7fffffffff7efffe7f9ea7def9ffb3f7bf7fff8c6b2f19bd9,
    paths 4 0 3 1 4 0x18000000000000080004000410 0x7bfdff7e5ef3dffe77a7bffbdef7fdf6f5dee29fc27f0dbc8c45ba5d8a5ef4 0x73fdfffffffbdffe77efbfebfef6fffff7feffffd77f4fbe8cbdc7c8dcb34b,
    path 12 0 4 0x100000000000004020020000c2 0x6ffff1fdf3ffefffefffb1dff9fefffffdefefff8c262fec8fc8d571a9140a 0x6ffff1fdfbffefffefffb1dff9feffffffffffffcf3f7ffe8fb0ffffffdbf5,
    paths 0 0 4 2 3 0x10001000000000000098280100003a 0x7f37394fff3cf1ae10190c447e00790390251b8383c05dbf72ff397f41edc4 0x7dff395fff7ffeff98f90d5df6017fccaed9867bfec0f2f371270280922000,
    path 14 0 4 0x10000000000002c03003000130 0x733ffffefae6ffaed0efffeff63fdfde79ffde6e34e66349e13fff65a0311e 0x777ffffefbe7ffaeffefffffffbfffec6fffe7feffff3ffff7ffc698fffec0,
    paths 2 0 4 2 3 0x1800000000000040000c000d92 0x2afcdd04fe197eee058f1e7bdff781e6bc246293d90056be2ad0385d41e46d 0x33fcdf46ff7f7fee156fdf6bdeff83f7b7dafe43e900f9f3469e07c0900800,
    paths 8 0 4 1 2 0x10000800000000000258080300012a 0x4fdffdd8fbfeff357fee75cbfe017ffec9fe7b9004df7cbb77ff787f482cee 0x4fdf3df8fbffbf35ffee75dffe017ffffe7e6798f5df7fff7d27c3d0d62391,
    paths 4 0 4 1 3 0x18000000000000080807000478 0x6feddbffbfffefbffbfbfdedf9defdbfdfbeef9bfdd377ff77d632dc1babf8 0x7feffbff5ffffffffffbffffffffffffcdff739ffff37fff7fff5fbbfe2d87]

def d5_12344 : Block :=
  reference 5 12344 3 [
    path 24 1 2 0 7 7,
    path 28 0 1 0 7 7,
    path 24 0 2 0 2 7,
    path 26 0 2 0 1 7]

def d5_13334 : Block :=
  reference 5 13334 13 [
    path 18 2 3 0 0x1f5f 0x1fff,
    path 24 1 2 0 0x1fff 0x1fff,
    path 20 1 3 0 0x13ff 0x13ff,
    path 28 0 1 0 0x1fbf 0x1fff,
    paths 16 0 1 2 3 0x205 0x86d 0x1df2,
    path 26 0 2 0 0x1fff 0x1fff,
    paths 16 0 2 1 3 1 0x13a8 0x1bdf,
    path 22 0 3 0 0xfff 0xfff,
    paths 16 0 3 1 2 1 0xeae 0xedf]

def d5_22222 : Block :=
  reference 5 22222 14 [
    path 4 3 4 0 0x334b 0x3ff4,
    path 16 2 3 0 0x2ec9 0x2efe,
    path 6 3 4 0 0x224b 0x3ff4,
    path 18 2 3 0 0x3f43 0x3ffc,
    path 16 1 2 0 0x2e6b 0x2ef4,
    path 24 1 2 0 0x3feb 0x3ff4,
    paths 0 1 2 3 4 0 0xe20 0xe20,
    path 16 1 3 0 0xe20 0xe20,
    path 4 1 3 0 0xe20 0xe20,
    path 20 1 3 0 0x31d8 0x31db,
    paths 0 1 3 2 4 0 0x31da 0x31df,
    path 4 1 4 0 0x3fe9 0x3ffe,
    path 12 1 4 0 0x2e63 0x3ffc,
    paths 0 1 4 2 3 0 0xe20 0xe20,
    path 5 3 4 0 0x3f4b 0x3ff4,
    path 17 2 3 0 0x22e9 0x22fe,
    path 7 3 4 0 0x2e4b 0x3ff4,
    path 19 2 3 0 0x3363 0x33fc,
    path 17 1 2 0 0x266b 0x26f4,
    path 25 1 2 0 0x3bcb 0x3bd4,
    paths 1 1 2 3 4 0 0x220 0x220,
    path 17 1 3 0 0x220 0x220,
    path 5 1 3 0 0xe20 0xe20,
    path 21 1 3 0 0x31d8 0x31db,
    paths 1 1 3 2 4 0 0x31da 0x31df,
    path 5 1 4 0 0x37e9 0x37fe,
    path 13 1 4 0 0x2a43 0x3bdc,
    paths 1 1 4 2 3 0 0xe20 0xe20,
    path 16 0 1 0 0x26f4 0x26ff,
    path 24 0 1 0 0x3bf4 0x3bff,
    path 4 0 1 0 0x3dfe 0x3dff,
    path 12 0 1 0 0x3ffc 0x3fff,
    paths 4 0 1 3 4 0 0x3ff0 0x3ff9,
    paths 16 0 1 2 3 0 0x1dfa 0x1dfb,
    path 16 0 2 0 0x698 0x6bb,
    path 24 0 2 0 0x3b70 0x3b7b,
    paths 0 0 2 3 4 0 0x20de 0x20df,
    path 18 0 2 0 0x37c0 0x37eb,
    path 26 0 2 0 0x3ae0 0x3aea,
    paths 2 0 2 3 4 0 0x31dc 0x31df,
    paths 0 0 2 1 3 0 0x31df 0x31df,
    paths 16 0 2 1 3 0 0x3fe4 0x3fe6,
    paths 0 0 2 1 4 0 0x2cf4 0x2cff,
    paths 8 0 2 1 4 0 0x3ff4 0x3fff,
    path 16 0 3 0 0x20de 0x20df,
    path 4 0 3 0 0x31d4 0x31df,
    path 20 0 3 0 0xe20 0xe20,
    paths 0 0 3 2 4 0 0xe20 0xe20,
    path 18 0 3 0 0x31dc 0x31df,
    path 6 0 3 0 0x31d4 0x31df,
    path 22 0 3 0 0xe20 0xe20,
    paths 2 0 3 2 4 0 0xe20 0xe20,
    paths 0 0 3 1 2 0 0xe20 0xe20,
    paths 16 0 3 1 2 0 0x3fd0 0x3ff9,
    paths 0 0 3 1 4 0 0xe20 0xe20,
    paths 4 0 3 1 4 0 0x1fda 0x1ffb,
    path 4 0 4 0 0x898 0xcbb,
    path 12 0 4 0 0x3750 0x3f7b,
    paths 0 0 4 2 3 0 0x31d4 0x31df,
    path 6 0 4 0 0x39c0 0x3deb,
    path 14 0 4 0 0x36c0 0x3eea,
    paths 2 0 4 2 3 0 0x31d4 0x31df,
    paths 0 0 4 1 2 0 0x37fe 0x37ff,
    paths 8 0 4 1 2 0 0x3bfc 0x3bff,
    paths 0 0 4 1 3 0 0x31df 0x31df,
    paths 4 0 4 1 3 0 0x3de4 0x3de6,
    tour 5 0 0x80a 0x3ac0]

def d5_22224 : Block :=
  reference 5 22224 20 [
    path 16 2 3 8 0x922fd 0xff602,
    path 18 2 3 8 0x2bfd 0xfff02,
    path 16 1 2 4 0xfe61d 0xff6ea,
    path 24 1 2 0xc 0x66f3d 0xfffc2,
    path 16 1 3 0 0x6748c 0x674cd,
    path 20 1 3 0x8c 0xfe70d 0xff7f0,
    path 17 2 3 9 0xf77f1 0xff7ce,
    path 19 2 3 4 0x67f35 0xffeca,
    path 17 1 2 0x8d 0xff759 0xff7a6,
    path 25 1 2 0 0x23f79 0xbbe8e,
    path 17 1 3 8 0x27385 0x27348,
    path 21 1 3 8 0xfb601 0xfb7fc,
    path 16 0 1 0xc 0xde62d 0xdf6f2,
    path 24 0 1 0xc 0xbef05 0xbfffa,
    path 20 0 1 9 0x6f7c9 0x6f7b6,
    path 28 0 1 0x80 0xfbfc5 0xfbe3a,
    paths 16 0 1 2 3 0 0xfffcd 0xfffdd,
    path 16 0 2 4 0xa00d 0x2f0f8,
    path 24 0 2 0xc 0xf6f05 0xf7ff8,
    path 18 0 2 0x88 0x9998d 0xbd970,
    path 26 0 2 0x88 0xef685 0xef668,
    paths 16 0 2 1 3 0 0xfd736 0xfc77a,
    path 16 0 3 8 0xd86c1 0xf96be,
    path 20 0 3 0xd 0x2d36d 0x6d7f2,
    path 18 0 3 8 0xdbf4d 0xfbfb2,
    path 22 0 3 0x84 0xbeb8d 0xffe72,
    paths 16 0 3 1 2 0 0xdffed 0xdfffd,
    tour 5 0x84 0x40028 0xcae00]

def d5_22233 : Block :=
  reference 5 22233 396 [
    path 4 3 4 0x80000000000000000000ac2600000098 0xcffdde3fffe1e23dffdf9bf07e1eefe8d87f74fffd9fbdff1ff9f8f61c033002781c00801361c6f04034300f6be6106c67a 0xcffddfbfffe7e23dffdffbf3ff1ffffefbfffffffdbfbfff7ff9f8f79c0bf037ff940f81bfffff3f83cbc0119d986992880,
    path 16 2 3 0x80000000000000000000c820600000b0 0xfffffdbffff9f7e31fddff737effeffefdf86bffff7fe5fb9ffff5975e0be032e1fc0c00ae64000f0388151de27f14607be 0xfffffdfffffff7e31ffffffffffffffffffffffffffffffffffff5fffe0ff03ffff7ff81ffffe0f3c3ffea130199ef9d040,
    path 8 2 4 0x2000000000b8 0x3852f8073fce01c000e61ffff82cf3f05ffc7ffff3fc43fbff86000840002007f03b600013fc000000000501000000401ae 0x3852f8473fce01c000e61ffff82cf3f15ffc7ffff3fc5bffff8600086004200ff03b630053fe0000000002038000f3e0050,
    path 2 3 4 0x220000000 0x1a00038c021e01ce000e00001100808a003800000000000002008000003d0000c0000802c01dffb0000000c7dfe0000200 0x1a00038c021e01ce000e00001100808a003800000000000002008000003d0000c0000802c01ffffc000000c7fdc0810c00,
    path 6 3 4 0x80000000000000000000080000000080 0xd9e1f80737b0d9c37cdefc7c7dc6a2c60c7974b9fdde3dfe9ffdcecc7bf00f401918007c02264040ec3c3052c206516c6fb 0xdffdffbf7ff6fbe37fdfffffffcff7f6fffdfffffdffbffffffdfefffffbeff7eed40f7dbfd860802fc3c86d60612082000,
    path 18 2 3 0x80000000000000000000200200000051 0xffedffbff739e9ddffddfdff79d7adbffdffeb6ffe7fa5f29ffcba9c63fbdf708dfc0cfe8c26fd2ebe88156ef75e59605ff 0xffffffffffffeffdfffffffffffffffffffffffffffffffffffffbffffffffff7ff7ffffdfd9fffeffffeafd7fffae9de00,
    path 10 2 4 0x2802200000d1 0x39f0f83fff7fefcff4e6fff3f9fefbf9fffffffff3fe27f3fffdfb0e61f3ffc7fc7b60fe2ee5ffc3bc00056efe5d04005ff 0x39f2f87fffffefcff4e6fff3f9fefbf9fffffffff3fe7ffffffdfb0e61f7ffcffc7b63fe7fffffcffc0002ed7ffffff0e00,
    path 24 1 2 0x20000008 0xfffffffffffff7e3ffeffffffffffffffffffffffffffffffffffd7fffffffffffffffffefffe0ff03ffffefe3fdfed15f1 0xfffffffffffff7e3ffeffffffffffffffffffffffffffffffffffd7fffffffffffffffffffffe0ffc3ffffffe3fffffd7ff,
    paths 0 1 2 3 4 0x8000000000000000000028206000008a 0xffedf9be23bcee231f99f0ffe9ef01b6a3404b67ae77a433db7bf3961c0bc03712fa9f01ff22008c2af7e41f0267d528630 0xfffdf9bffffeee231fddfb7ff7eff3f6fbffeb67fe7fa7f3fffbf3961c0bf037eef2bc81ecfde0c0fef7f21c6001a4cc044,
    path 16 1 3 0x800200000a2 0xfffff9fee86fe7e11ffdfbcfef3f5adefe07ffffce71c332923ff19e5c0bf037eeb99f01ae3a00c782f7e40de23e41403cc 0xfffff9ffffefe7e11ffdfbfff73ffbffeffbfffffe7dc3f3ffbff19e7c0ff03f7eb9dc81fffde0fbc2f7f31f63dcf9fc410,
    path 20 1 3 0x800000000000000000002c060000009b 0xffffe7fdfff9f9dffedffffc6fefafecfffff4df7fdffdffcdfffeedfbf3df62df6eb3ff0f66fe2e3dcfee7b1b11596611f 0xffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffff7ffffff7ffffffffffbfcffffa89aee0,
    paths 0 1 3 2 4 0x640660000078 0x9f2da7bdff1f15ee0467df018d4afe93d773499701e7d221fe40c61a204d00a995400803f41db338008000c7ffe00016fa 0x9f2de7ffff1f15ee0e6fdf3f9d4afe9fffff79971be7d3e1fe40c69a207d00b9d5403803ee7ffff410809009d992e11900,
    path 8 1 4 0x80000000000000000000200000000028 0x852d8473fc8014000e41bf3e02ce3f15ff47fb9f03c43337f8600002004200bf03bf0001364000000000601000010600fe 0x852d8473fce014000e41bf3f82cf3f15ffc7fb9f03c43337f8600082004200ff033f30052fe0000000003018000e180150,
    path 12 1 4 0x2600000081 0xfffffffffbefe7efffc7efbcfd3ffbfffe7ffeffffdffffe9ffff91e7fffffffffbffc8fbff9ffc37ff7f47f7c1e5008067 0xffffffffffefe7efffefefbcff3ffffffffffffffffffffffffff97fffffffffffbfff8fffffffcffffffbfffffef97cf98,
    paths 0 1 4 2 3 0x80200000062 0xdffff9fde867e3fdfdffef8cd71b5adafd8ffcfeddd1dbfe923df89e5c0bf014ee880381031fdeb8c2c3c01dfbe2414e398 0xdffff9feffe7e3fdffffefbcff1bfbffee7bfcfefddddbffffbdf89e7c0ff03f7e880c81bff9ffff82f7f10f7fdc5bf2c80,
    path 1 3 4 0 0x1f00000000001c000000000 0x1f00000000001c000000800,
    path 5 3 4 0x80000000000000000000ac2600000098 0xc7fd9fbdffe7e200f49bfbe3e31eefeefbe7f4fffdbfbffd7ff9f86781f33bc37e1401ed1211c0f04010305f63e6406c6fb 0xc7fd9fbdffe7e200f49bfbe3e31ffffefbe7fffffdbfbffd7ff9f86781fbfbc7ff9c0fed3fffe03f83edc06181987992000,
    path 17 2 3 0x80000000000000000000c820600000e1 0xfffffdfdfffffffe1ce6fe72a9ffefffafebebfffffffffffffff7f7dffbefc3eff40f4d2e701f0f03ae546dfe7f44607ff 0xfffffdfdfffffffe1ce6ffffa9ffffffffeffffffffffffffffff7ffffffffc7ffffffcd7ffffff3c3fffb731d99ff9d800,
    path 9 2 4 0x200000000079 0x3852b8473fce01c008de1fef5e2cf3f15f747ffff3fc5bfdff860061c1f02fc4f03b626c12b8190000000461140020401ff 0x3852b8473fce01c008de1fef5e2cf3f15ff47ffff3fc5bfdff860069e1f42fc7f03b636c53fe1900000003639c00f3e0800,
    path 3 3 4 0x660000000 0x1a10030c031f822e019000806100800000000000002240000600e901dc0d080080000a02c01c0b38000000443fe0000601 0x1a10030c031f822e019000806100800000000000002240000600e901dc3d0800c4000a02c01e0ff4000002c61990810000,
    path 7 3 4 0x80000000000000000000080000000000 0x1660f98d37a7c1ff67801c7fe0d6a2c8efd1f4b9f1fe1bffffbdc8f9efc0068313100119012608c0ec18303ebf060168efa 0xd7fdffbd7ff7fbff679b1fffe2dff7f8ffd5fffffdfe3ffffffdf8ffefc3e637e2dc031932d80f022fe5c8015d707882800,
    path 19 2 3 0x80000000000000000000200400000000 0xffedfffdf63f31fffffffdfcafd7ad381fdc6b6ffffe3ffffffc34e9fe3046b38ff403bb0436020c3eae542efc3c01603fe 0xfffffffdffffffffffffffffaffffff85fdc7ffffffe3fffffffffeffff3777f7ffff3bf57d9e2f8bffffb9d7fdffe99c00,
    path 11 2 4 0x280660000000 0x39f1f877fe7ffffffcdf1ffb5efefbf8de77fffff3fe3ffffffdfffffdb3f184f07b62962da102a3bc00042efb192c001fe 0x39f3f877fffffffffcdf1ffb5efefbf8dff7fffff3fe3ffffffdfffffdf3f14ffc7b63b67eff62effc00038d7ffffff0e00,
    path 25 1 2 0x82060000090 0xfbfffef7fffffffffefebffffffffffddfffffffffffffffffffffffffffff3ffdffffffeffdefbf01cfee8dfdf9aed184a 0xfbfffef7fffffffffefebffffffffffddffffffffffffffffffffffffffffffffdffffffffffefffc3ffffff7ffffffdff4,
    paths 1 1 2 3 4 0x80000000000000000000e8206000009b 0xfdcdf93e02bdfe2b0d5f09fd1eff013aa87bcb67af57a43bdb3bf7f79dfbcbf412fa9d6df306080e2af7f43f7677d520661 0xfdfdf93efefffe3f0d5f1a7e1efff3fab87feb67ffffbffffffbf7f79dfbfbf7e2f2beede0f909e2fef7f2701d11accc804,
    path 17 1 3 0x820600000e3 0xfbfff8f6e87fffff16461fee183f5ad5187c7fffcff3ff3e927ff7ffddfbeffce2f99dcdae1e0b8f02f7f52d9e7f414079d 0xfbfff8f6feffffff16461fff183ffbf508787ffffffffffffffff7fffdffffff7ef9decdfff9ebf3c2f7f37f7d99f9fc800,
    path 21 1 3 0x80000000000000000000240400000010 0xfdffe77ffffff9f6fdffffdff7ffafeb7d8ff4df7fefdfffedfff8d87f610cdadd66b97a0274180c7dcb8e6b1a22416e33e 0xfdffff7ffffffff6fdffffdffffffffb7d8fffffffffdfffedfff9fffffdff3ffdfffffeff7ff9fbbffbbb9cffdcd892cc0,
    paths 1 1 3 2 4 0x640660000078 0x1b3da39dff1e97ee0b1fd93a7c4afe8ff8fb499701e772f7fe40af13fe0d6839d5c01a03f41d6338008014c7ffe10017fb 0x1f3de3dfff7f97ee8bbfdd8a7d4afe8ff8ff79971be7f337fe40ef9bfe7dfcb9d5403ec3ef7f7ff410809609d996e11800,
    path 9 1 4 0x80000000000000000000200000000079 0x852d8061ec80140085e1fbb1e2ce3f0187c3fb9f01c5b337f860061a1e02fc2f03bf26c1360060000000761180010601ff 0x852d8063ece0140085e1ff81e2cf3f0187c7fb9f1bc5b3f7f860069a1e42fcff033f36c52fe0600000003619c00e180800,
    path 13 1 4 0x842600000080 0xf5ffff3ffbefe7f7f5bbf7efe33ffbfaf7f7fefffffffffffffff9ffee3bfb77fdbffdafbf9919e37dc7e435151e28001e6 0xf5ffff3fffefe7f7f5bbf7efe33ffffaf7f7fffffffffffffffff9ffef3ffb3ffdbfffeffdff79effffffb9ffffef97ce18,
    paths 1 1 4 2 3 0x866000000e2 0xd3ffb8f7e867e3fdfe9b17ef461b5ad556747cfecdf3fd8df27df87e59f33facea8807ed003fdb7042e5c159dfe6414e799 0xd3ffb8f7ffe7e3fdfe9b17ef461bfbf547f07cfefdffffdc9ffdf8fffdfffffc7e980cedbd99fbbf82f5f12f79987bf2800,
    path 24 0 1 0x28 0x39f2fe77fffff7e3fcfebffffffffff9dffffffff3fe7ffffffffdeffff77fcffffff3ff57ffe03c83ffffefe3f5ffe14d1 0x39f2fe77fffff7e3fcfebffffffffff9dffffffff3fe7ffffffffdeffff77fcffffff3ff57ffe03c83ffffefe3fffff17ff,
    paths 0 0 1 3 4 0xc02060000000 0xd7af21f8c031e9c31f19000c06d0080fa00380000c43e4008065f200400fc03800400c00ac00000f3c00001c627f040c700 0xd7af21f8c031e9c31f19000c06d0080fa00380000c43e4008065f200400fd0380c400c80ac01e0f3fc00001001990c1c100,
    path 28 0 1 0x2600000000 0xff7ffbfffffffffffffffffffffeffffffffffffffffffffffffffffffffff3ffdfffffffffffff36fe7cf3ffd9fff9f8f0 0xff7ffbfffffffffffffffffffffeffffffffffffffffffffffffffffffffffbffdffffffffffffffefffff7fffffffffffe,
    paths 4 0 1 3 4 0x80300000000000000000000200000209 0xd1f3fff5dad2fb7f7fdefff13fd7fb39ffffbdfafdd87efffbfcfef79ff7f7caffc40cbd1771f7acf3afd82d6f754c3872b 0xdfffffffdef3fabfbfdfffffffdffb7fffffbdfafdfa7ffffffdfefffffff7bfffdc03fd3ffffffebbbfd86feb5f7d00d90,
    paths 16 0 1 2 3 0x300000000000000000000020000000 0xdfffe7ffeffdffffffdfff7ffbdffedffdfff38ffc7fed3fc97fffd5ffffdffa8e53fcbeac75e2fffd76bfbcebf549587d6 0xffffffffeffdffffffffffffffffffdffffff38ffd7ffdbfedfffffffffffffffe7bffbeee77ebffff7efffe7ffff89cf61,
    paths 8 0 1 2 4 0x440660000000 0xfe7ff9eefda787dffbef1ffff62c3bff2ff7cf77fff7d6fbffe7f96fe1fcfffff8187ffebffdc6333c0005ff6bfe304c7d6 0xfe7ff9efffa787dfffef1ffffe2c3bff7fffcf77fff7d6ffffe7f96fe1fdfffffc387ffeffffe6ff7c0005f39d98f9fc979,
    path 24 0 2 0x28 0xbe7afbefffef87e3fefe7fffff2fffff7ffffffffbff5ffffffff9effffdffffffbbffffffffe0ff43ffffffe3fef9e85d1 0xbe7afbefffef87e3fefe7fffff2fffff7ffffffffbff5ffffffff9effffdffffffbbffffffffe0ff43ffffffe3fef9fc7ff,
    paths 0 0 2 3 4 0x8000000000000000000028002000008a 0x47e54dbff735f80315bbe473e7dcfffefcfc6b67a506a40b4341f601020bd0371d5c0f00bf2200c7bd08090f623f5520230 0x47f54dbffff7f80315b9e473e7dcfffeaf7beb67a5a6becf63c1f669a20bf037ed540c80acfde0fbfd08081c63dd2edd440,
    path 26 0 2 0x280220000080 0xfffffffffffffffffffffffffffffffddfffffffffffffffffffffffffffff3ffffffffffefdef3bafffff3d7fddf9d0c52 0xfffffffffffffffffffffffffffffffddfffffffffffffffffffffffffffffffffffffffffffefffefffff7ffffff9fcffc,
    paths 2 0 2 3 4 0x800000000000000000004e02200006ab 0xc7edefaff131faff773b7bebe0cafd3af1ffeb67ac07a433827b389e7ff80ff3ad5c0ffcbf23ee2e3108092377345970251 0xd7fdefbfff77fbfff7b9ffffe7defd3ab67feb67eda7beffe3fbfef7dff97ff77d540cfcacfdefb67908087c1d1b2e8d800,
    paths 16 0 2 1 3 0x402 0xfffffffffff7fffffffffdfffffffffffffffffffbffffffffef5ffff7f2dff7ffdc7fffbffbffb7ffafddffffff7f592fe 0xfffffffffff7fffffffffffffffffffffffffffffbffffffffef5ffffff3fffffffc7fffffffffffffbfddfffdfffefdef9,
    paths 8 0 2 1 4 0x200200000000 0x19f3de37fffffff7fcffbffffbdffff9dfff7ffff1fe7f3f7fddffffaff77fcfffdff3ef13ffd938bfffffedffe377c32b4 0x39f3fe77fffffff7fcffbefefbfffff9dffffffff1fe7fff7fddffffeff77fcffffff3ef57fff93cbfffffefffddfff3deb,
    path 16 0 3 0x80000000000000000000200000000010 0xbffa7dffffb5f1c31ee2e47db9dcfffebff3e866bb5f64cbdb67f469e20fd03f8d5ffc80ace5e0ebc1080f1fe35f7d284de 0xbffa7dfffff7f1c31ee2e47eb9dcffffffffe866bbff7fcfffe7f469e20ff03ffd57ff80ffffe0ffc1080e1c63ff2edd760,
    path 20 0 3 0x282600000099 0x7f77f9ffffffff7cfd4f9dbb7ed7fffcffeffffff7fefffffffffff79dff1fda1bdff3ff1371de707e3ffffb5be7556c67f 0x7f77f9fffffffebcfd6ffdbfffd7ffffffeffffff7feffffffffffffddfffffbbfffffffffffffbfbefffeecfd99fe11980,
    paths 0 0 3 2 4 0x7a 0x3841e045284e07fce05f1a334e2b5011480c739973e819e3801e01965c002000f0abf30011361f00021302039c004062184 0x3851e0453fce07fce05f1bbf4e2b501159e8779973e81bffec1e01965c04200e62abf00143581f0002e7f6011c00d182880,
    path 18 0 3 0x80000000000000000000440660000051 0xfedfffcf3f19ef3cebbfffbfbffafd3d17f46866be5fe4f3927a0bf79ff8dff3395ffcfeace5cb33bd080fbffffe71607ff 0xfedfffcf3f5fef7cebbffffcbffefd3d57fc6866fffffffffffa0bffbffffffffd77fffebfffebff7d080ef01d99ae9d800,
    path 22 0 3 0x280000000080 0xdfeffffff7b7f1ef7edffe7f7fbfffdbffdbffbdfdfffffffffffc6de2b1da401ed3bbcb0617fce2c337f75ff3d6494c5fa 0xffffffffffffffef7ffffffffffffffbffdffffffffffffffffffe7dfebfde3feffbbfefbff1ffef03fff62c7fff7e11e00,
    paths 2 0 3 2 4 0x802200006fa 0x39e3a07de01ef9dee4c7fdcf4d555b18fc4bf38953e864d0807c0e1c59f3d7000cabf3b23f11f0ea8e1302ce7d540972385 0x39e3607de7bffffff0dffe7f4fff5bf8fddff79973ea7fefec7c0f9e7df7ffcc6eebf0ff6d19f7eeeee7f6ed7fffd882c00,
    paths 16 0 3 1 2 0x200000000420 0xffdfffbffdef7ffff7fffffffffff9fffefefffff7ffdff7ff9ff7fffffffffff7ffffffd7ff9f3b03ffffed9e5df9f22b8 0xfffffffffdef7ffffffffffffffffbfffffffffff7ffdffffffff7ffffffffffffffffffd7ffbf7f83ffffffbf9ff9f6ddf,
    paths 0 0 3 1 4 0x80000000062 0x3851f007284e063ce0df1fcf5e2fd3d04e0c77df53f81bee901a019e1c002004e2b9d301033e1f0002e7f3039c00514209c 0x3851f0073fce063ce0df1fff5e2ff3f05ff877df73f81bfffc1a019e3c00200772b9d00153d81f0002f7f7031c00f3e2880,
    paths 4 0 3 1 4 0x80300000000000000000020200000208 0xbfbcdf1fefade3fdfebbdb72ef3beef6abffea65ab47b4337bfbf8cbdfb1aee7eeabfcef3965e3a22fd76bdddd0218f46d7 0xfffdffbfffefe7fffffffffff73feefeffffea65bbe7be7bfffff9f7ffb1af77feb3ffefeeffeae76fdf7ff87ff0ebc8860,
    path 8 0 4 0x8000000009a 0x384070473f4601c000c2047f580cf3f14f0c634733f800cbd806000840000004101bf3001336000000000603000001201e4 0x385070473fc601c000c2047f580cf3f15ff8634733f81bcffc0600086004200fe01bf00041d8000000000702000072c0000,
    path 12 0 4 0x2002200000ab 0x7e75fbebffef8637f9ff7bc3ff0bffff7bf77fffd7fe9fffffdff9f78ff9fff7ff9bff8fbfffd9fb3ff82eeffdfe7102337 0x7e75fbebffef87f7fdff7bcfff0bffff7bf7fffff7fe9fffffdff9f7effdffffffbbff8ffffff9ff7ffffffdffdcfbfecd8,
    paths 0 0 4 2 3 0x80000000000000000000000000000040 0xbffabffbdfa9e1c11ec6fbcfb934fffab3f79cfeda5f76f09267f861c007d02b1d3f60803ee5fefe8108021efbf479644f6 0xbffabffbffefe1c11ec6fbccb934fffffbf79cfedbff7ffdffe7f861c00ff03ffd376f80ffffffffc108061dfffea818f18,
    path 10 0 4 0x8c26000000fb 0x39e2f077f87fee9ff4861fc358faf938d64fe34773fa64e3907bfb0e61f31fc0a85bf3fe1337c6303c0006ed7be70560785 0x39f2f077ff7fee9ff4861ff358fef938d7ffe34773fa7ffffc7bfb0e41f77fcf7c7bf0fe05d9e63cbc0007e21d99fe90800,
    path 14 0 4 0x80000000028 0xcfbfdffb7fb77b6ffffffffffffffedaefb1fff9fdbfffff7ffffeffbe5bedf7dfdfbf3fbfe07fc2c3f82e0f7f177c0212a 0xffbffffb7fff7feffffffffffffffffaefb1ffffffffffff7ffffeffbe5fef3fffffbf7fbefe7fc2c3ffff3dff777feeed0,
    paths 2 0 4 2 3 0x80000000000000000000224440000650 0xfe3ffffbdfa9dfb7fddfe53fbfbef6dd2fb39cf8be5fd0f29207cfffbff1df838c3f645e02e439f3ed000ac95dbc797c5ff 0xffbffffbdfefffffffdffffcbffefeddefb3fcfeffffdbffffffffffffffffffdd776fdefae6597b2d080eb09bd9a810800,
    paths 8 0 4 1 2 0x80000000002 0x39f2fe7f7bef67e35cdeffeffd3fffe9fff9fffff3fe7fffb67bf9effff3efc7ffbff37f7ffe7fc3c3ffffef7f5ef9004f2 0x39f2fe7f7bef67e3fcfeffffff3fffe9fffdfffff3fe7ffffffbf9effff3efcfffbff37f7ffe7fc3c3ffffeffffef9f0edd,
    paths 0 0 4 1 3 0x80000000000000000000200000000000 0x9f0de3fdff9f00200e6ffb3b9fcfff8fff7bcb8f01e3f337fe20c69a203f003fd7ff3803ee7fdffc1080a0df7fe386147c 0x9f0de3ffffff00200e6fff0b9fcfff8fffffcb8f1be3f3f7fe20c69a203f007fd77f3807fffffffc1080f0dffffef91efa,
    paths 4 0 4 1 3 0x80300000000000000000022000000238 0x7fedaebaf33d0effeddffd7fd77d57fe9fdfcb674777a48c821fa3f7fffb5fd59f77fc7e111423708d7ebad777fe6835015 0xffed7fbff7ff9ffffbfdfffffffddffeff7beb6747ffafccc35fafbf5ffbdff76f7ffcfec4984e3baf7effe655ddbe51c40,
    tour 5 0xe82040000028 0xcfed85fe6336194203fff75ed3fd8698410050800dac00000011a06900000030914f2000132400002a3d110d624441405d0 0xffff7fff6ffd1ea243fff7dffbfdc7f841007fffff561bd9491fa00803f0063f6df7b03b000000c0adcfee1000000008000]

def d5_22244 : Block :=
  reference 5 22244 4 [
    path 24 1 2 0 5 0xf,
    path 25 1 2 0 0xf 0xf,
    path 24 0 1 0 0xf 0xf,
    path 28 0 1 0 0xf 0xf,
    path 24 0 2 0 0xf 0xf,
    path 26 0 2 0 0xf 0xf,
    tour 5 4 1 8]

def d5_22334 : Block :=
  reference 5 22334 93 [
    path 16 2 3 0x1800000004900 0x1a8cc0e030bb82d8c171afe8 0x1fbde1e1efcc017e16801010,
    path 18 2 3 0x1800000004901 0x1946fff830bbf28dcd79afe9 0x1ffffefdefcc757f3f8e1016,
    path 24 1 2 0x10080 0x1fff9ebd82bfff519a7fef6a 0x1ffffffffffffffffdfeffff,
    path 20 1 3 0 0x1fbbfbf1ffffcffeeffffffb 0x1fbbfbf3ffffcffeefffffff,
    path 17 2 3 0x1800000018901 0x159cece830f823ffdf566b60 0x15bcede87fefa77f1fb7f4bd,
    path 19 2 3 0x21800000174901 0x6521bf430526388d4c42b21 0x165efafcffedf77a37bbf4ba,
    path 25 1 2 0x800 0x1ffffe7f92bbf4b61ffdf7ef 0x1fffffbfffffffffffffcfff,
    path 21 1 3 0x80 0x18ef7ffbffffe7dfefffff7e 0x18ef7ffbffffefffefffffff,
    path 28 0 1 0 0x1fffffffffffffffffffffff 0x1fffffffffffffffffffffff,
    paths 16 0 1 2 3 0x2000000000000000c01 0x17eff9f5d3e6b7bf67ffcc64 0x1fffffbdd5a675ffebdff3ff,
    path 24 0 2 0x2000000000000000001 0x1ffb5dfeffffbfd1ea7ffffa 0x1ffb5fffffffffdfefffffff,
    path 26 0 2 0x400 0x1fffeffefffffff4aff7fbfd 0x1fffffffffffffffefffffff,
    paths 16 0 2 1 3 0x2000001 0x1bb4ff1b5b7bea7ffcbf9fca 0x1fb7ffebfbfbeefffffe6fbf,
    path 20 0 3 0 0xd37fb73db77cfaefffffffb 0xd37fb73ff77cfaeffffffff,
    path 22 0 3 0x10000 0x1effffdfdbfffffffffefffd 0x1effffdfffffffffffffffff,
    paths 16 0 3 1 2 0x2000000000000000801 0xdda86ffbeddbbffefaff7fa 0x1fdbb5ffbfddff7fefafffbf,
    tour 5 0x21000000360000 0x1e0c334ec0a8d418c049fc88 0x1e4c799fefdf3ffa27f00330]

def d5_22444 : Block :=
  reference 5 22444 2 [
    path 28 0 1 0 3 3,
    tour 5 2 2 1]

def d5_23333 : Block :=
  reference 5 23333 145 [
    path 6 3 4 0x11038000000000004 0x1bf7ffedff3dbfefb1cfff8c7a3d7518c38f8 0x1fffffffffffffffffffeef7ffffffffff7ff,
    path 18 2 3 0x18000000000000 0x1fffffedff3dbffff1dfff867f7ff7bbf72fe 0x1ffffffffffffffffffffffffffffffffffff,
    path 10 2 4 0 0x1dffff6dfffdbf7ffefeff87bf7ff7bb7427e 0x1dffff6dfffdbf7ffefeff87bf7ff7bb7437f,
    path 24 1 2 0 0x1fffff7fffffff7ffefeffffbfbfffff68f7e 0x1fffff7fffffff7ffefeffffbfffffff78f7f,
    paths 0 1 2 3 4 0x58100001800064 0x14197014bc2291404000187f9466d2a35c100 0x141ee01be7f34efffe003ffa0edbaf6714e00,
    path 20 1 3 0 0x141ffb7ffff7dfffffdfffffbfffffff7cffe 0x141ffb7ffff7dfffffdfffffbfffffff7cfff,
    paths 0 1 3 2 4 0x8000000000001041000000000024 0x19fce405ee38a1efee003f87d95d549b92342 0x1dfff409f7f93effb0002e804e3ba720c3000,
    path 12 1 4 0 0x1007101ef9f3df001ea4007f93ac79dc68f77 0x1007101ef9f3df001ea4007f93ac79dc68f77,
    paths 0 1 4 2 3 0xb9000000000000 0x1203031411a288000808007bb100118800b46 0x1203133a19e35f001e1000742084495408428,
    path 7 3 4 0x20000000000064 0x15fffffffe3fffbf36ee7ffdfefb6d5efbd08 0x17fffffffffffffffffffffffbffffffeffff,
    path 19 2 3 0x800004 0x1fffffffff2ffffff6ffffffeffffff7f3f6b 0x1ffffffffffffffffffffffffffffffffffff,
    path 11 2 4 0 0x1dff7ffef4ffffdfbfff7ffff7effbfdf6ffa 0x1dff7ffefffffffffffffffffffffffff6fff,
    path 25 1 2 0 0x1bfe7ffeffffffeffffffffffffffffec6fee 0x1bfe7ffefffffffffffffffffffffffddefff,
    paths 1 1 2 3 4 0x11040180001c00864 0xffdc8973e0ac17fa767cbb7dc66dbe35c811 0xff9fbbbe5ff4eff7f63daeb86cba763b6780,
    path 21 1 3 0 0x1ffdfbffffffdfeffafffffffbefffffecf7e 0x1ffdfbffffffdffffeffffffffeffffffefff,
    paths 1 1 3 2 4 0x8000000000000041000000000864 0xdfabf27ee34e0dde863ffb6199f5d9d90203 0xdfebfbbf7fd365df767fdd9cefbaf6665d90,
    path 13 1 4 0 0xfff5bbefdffdfffffe6ffffd3ae79dceaff6 0xfff5bbefdffdfffffe6ffffd3ae79dce2ff7,
    paths 1 1 4 2 3 0x10000000000000021080000000801 0x1dfc4bb61026c8beef6c37fbf32258dc88276 0x1fe44b920dee59ffff74fffde0840944aad99,
    path 28 0 1 0 0x1fffff7fffffffffffffffffbfffffff3cff7 0x1fffff7fffffffffffffffffbfffffff7cfff,
    paths 4 0 1 3 4 0x8008000000000060000001000100 0x161f137af647d0b68f3da32fb5c6daec74eec 0x161f7b7eeff75fbfbffbfff9bfefbb7c7cdff,
    paths 16 0 1 2 3 0x8008000000000000000008000144 0x165fcf3fb79f6f4dff3f5f7fbaf76f5e7ceb0 0x1fbbdf7fdfbfffffffbf6fffbfff7ffe7cfdf,
    paths 8 0 1 2 4 0x8000010 0x1fbf977f3df7ff945e3cb37e62ba5d57e3f0c 0x1fff9f7ffdf7ffd45efefffff3be7ddfe3f7f,
    path 26 0 2 0 0x1ffffffffffffffffffffffffffffffffffff 0x1ffffffffffffffffffffffffffffffffffff,
    paths 2 0 2 3 4 0x8000000000000019000000000211 0x1f6ffffcf7bf9ffff17bf7ffef6ff3baf61e3 0x1ffffffffbfffffffffffffe5ffffffef6efe,
    paths 16 0 2 1 3 0x18000000000000000000001000205 0x1ffffffbefdfe3fffffbffadfff7fffffe5f7 0x1ffffffff7dff7fffffffffffffff7e3feffa,
    paths 8 0 2 1 4 0x204 0xdc5781edfef5d575ee6bf7b9f67abac6c977 0x1dc7783effef5f7fdee6ff7f8fefbafc7cf73,
    path 22 0 3 0 0x1ffffffffffffffffffffffffffffffffefff 0x1ffffffffffffffffffffffffffffffffefff,
    paths 2 0 3 2 4 0x1000000800001 0x1dffddedfe3dbffbf05eff9eefff65bdc9a37 0x1dffddffff3ffffff1ffffe77a7f7f53ff3dc,
    paths 16 0 3 1 2 0x8000011 0x1ffffffffdebfffffffffffffffed97faff23 0x1ffffffffdefffffffdfffffc7faddffffffe,
    paths 4 0 3 1 4 0x33020000000800044 0xfe7dc9b3dffffefafe6bfffd3bc7cdfcbf37 0xfffdc9f3dffffffffc6ccf9d3be6dd7ebdf3,
    path 14 0 4 0 0x1fffffffffffffffffffffffffffffffffff7 0x1ffffffffffffffffffffffffffffffffffff,
    paths 2 0 4 2 3 0x8000000000090000000000044 0x1fff7bbd5cfa3fff75fff8ffb33665abd2bf2 0x1fffffff7cdaffff7ffffdf6fefefd6fe66bd,
    paths 8 0 4 1 2 0x8000004 0x19fedf7ff57fff6ffefe7effb32c711f2034a 0x19fedf7fe5fffffffefeffffb3be6ddf68f7f,
    paths 4 0 4 1 3 0x8000000010040000000000810 0x1bfd7bfefffbddebafff5dfffda9fad4d27ee 0x1ffd7bfeffff5febefffeef9ffebfbfcbedfb,
    tour 5 0x11008000000800000 0x1eff77e0ffff7eef3a5beeff6bdfef7d86674 0x1eff77e0fffffffffefffffffffffff7def6a]

def d5_23344 : Block :=
  reference 5 23344 5 [
    path 24 1 2 0 4 0x17,
    path 25 1 2 0 0x1b 0x1f,
    path 28 0 1 0 0x1f 0x1f,
    path 26 0 2 0 0x1f 0x1f,
    tour 5 0 5 0xf]

def d5_33334 : Block :=
  reference 5 33334 5 [
    path 19 2 3 0 0x1b 0x1f,
    path 25 1 2 0 0x1f 0x1f,
    path 21 1 3 0 0x1f 0x1f,
    path 28 0 1 0 0x1f 0x1f,
    paths 16 0 1 2 3 0x11 0x1c 7,
    path 26 0 2 0 0x1f 0x1f,
    paths 16 0 2 1 3 0x11 8 0x1f,
    path 22 0 3 0 0x1f 0x1f,
    paths 16 0 3 1 2 0 0x1b 0x1f,
    tour 5 0 0x1f 0x1f]

end Sheehan.Sheet
