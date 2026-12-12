import Conjectures.Sheehan.Rchunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem sweep_d5_01113 : Swept d5_01113 := by
  change Visited (meet d5_01113) (angles d5_01113)
  refine advanceRoute [⟨65,[(3,4)],⟨60,[],[0]⟩⟩,
    ⟨30,[],⟨61,[],[21]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2)],⟨37,[],[60,64]⟩⟩,
    ⟨54,[(3,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3)],⟨38,[],[4]⟩⟩,
    ⟨34,[(3,4),(2,3),(1,2)],⟨40,[],[93]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,2),(0,2)],⟨63,[],[4,15,9,3,14,8]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(0,1)],⟨62,[],[48,50,2,84,58,10,75,73,53,5,77,55,7,80,56,76,28,87,63,83,59,35,11,70,94,93,45,85,37,61,13,89,65,91,43,67,19,86,38,14,62,18,66,95,47]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2),(0,2)],⟨41,[],[10,11,17,18,24,25,143,105,229,107]⟩⟩,
    ⟨54,[(3,4),(0,1)],⟨43,[],[9]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(0,1)],⟨44,[],[60,40,64,73]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨47,[],[1257,1260,758,1009,1287,785,1036,1266,1267,765,1016,1288,786,1037,1316,1065,563,1357,855,353,1350,1099,597,1451,698,1200,1317,815,1066,564,313,62,1318,816,1067,565,314,63,1320,1069,567,1358,1107,856,605,103,354,1361,859,357,1351,849,1100,598,347,96,1352,850,1101,599,348,97,1359,1108,857,606,104,355,1385,883,632,381,1134,130,1465,1214,963,712,461,210,1453,951,449,1354,852,350,1355,1104,602,1362,860,358,1452,950,448,197,1201,699]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,3),(1,2),(0,1)],⟨45,[(3,4)],[127,119,102,99,2,115,18,165,68,111,14,124,164,67,120,23,152,55,169,151,54,157,60]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,2),(0,1)],⟨35,[],[825,1235,751,821,80,758,787,46,752,11,784,827,86,755,14,754,13,785,44,822,81,824,83,826,85,788,47,790,49,786,1247,1000,823,82,969,228,789,48,793,299,799,58,828,87,820,79,898,1401,797,56,877,136,1465,1218,1466,1219,903,812,318,973,232,829,88,830,89,921,180,930,927,410,657,958,217,1402,1155,953,212,952,211,970]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,4),(0,4)],⟨62,[(1,2),(0,2)],[25,28,33,9,37,13]⟩⟩,
    ⟨65,[(1,4),(0,4)],⟨47,[(0,1)],[1282,1283,781,1285,783,1284,1286]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,3),(0,3)],⟨45,[(0,1)],[99,1,11,97,31,113,118,109,22,16,56,18,130,98,58,67,40,15,123,111,112,63,156,71,57]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,3),(1,2),(0,2)],⟨35,[(0,1)],[750,779,780,39,818,77,753,964,1459,1212]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(0,3)],⟨36,[],[2054,1262,1989,1996,2009,1217,2013,2069,2058,1994,1202,2056,1264,1990,1198,2062,1270,2015,2055,1263,1992,1200,2011,1219,2010,1218,2021,1229,2060,4369,3577,2003,2085,1293,2082,1290,2070,2017,1225,2072,2083,1291,1995,1203,2014,1222,2059,1267,1750,958,2071,2002,1210,2026,1234,1921,1129,2027,1235,1648,856,2063,1271,2087,1295,1641,849,1599,807,2022,1230,2057,1265,2353,2012,1220,510,2114,1322,1877,1085,2306,1514,2008,1216,1760,968,4428,1345,2137,2231,1439,2016,2061,4465,1344,2136,2174,1382,1642,850,2095,1303,1763,971,2164,1372,2363,1571,2135,1343,2308,1516,2342,1550,508,112,2165,1373,1878,1086,1900,1108,1911,1119,1455,2247,2272,1480,4687,2325,1533,2110,1318,2132,1340,2134,1342,2245,1453,1903,1111,1751,959,1752,960,2259,1503,2295,2343,1551,2375,1583,2115,1323,2349,1557,1964,1172,2163,1371,2166,1374,2201,1409,2232,1440,2233,1441,1904,1112,2367,1575,2173,1381,2197,1405,2268,1476,2312,1520,2327,1535,2370,1578,2168,1376,2293,1501,4686,3894,2328,1536,2167,1375,2294,1502,2313,1521,2333,1541,2365,1573,2251,1459,2326,1534]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[(3,4),(2,3),(1,2),(0,1)],⟨49,[],[2472,2184,1024,1749,1458,2038,1893,2481,2336,161,16,1321,1176,2031,871,1886,2468,1598,2323,2040,1460,1895,2177,1017,1742,1794,2229,1649,450,2045,740,1465,885,1900,3347,3202,3057,2912,2767,2622,2255,1675,660,514,2109,804,1529,949,1964,2228,1648,1068,343,1793,633,2107,1527,1962,2082,1502,1937,1496,481,771,916,2076,1931,2247,1667,362,652,1087,1812,2541,2396,1236,320,2205,610,1625,1045,1770,2490,2345,1330,170,25,1185,2081,486,1501,776,1936,921,2108,513,1528,803,1963,948,838,1563,2143,2042,1462,1897,1768,2203,1623,471,761,906,1486,1921,2066,3440,3295,3150,3005,2715,2860]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,4),(0,4)],⟨45,[(2,3),(1,3),(0,3)],[127,22,102,2,99,18,115,165,68,111,14,124,164,67,23,120,55,152,169,151,54,157,60]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(0,4)],⟨36,[(2,3),(1,3),(0,3)],[4367,2810,1226,2018,434,3602,4394,1272,2064,480,4440,3648,2856,3999,3207,4395,3603,2415,2811,2065,1273,1669,877,481,85,2461,3649,2857,4441,3253,4045,483,1275,2067,4443,3651,2859,2462,3650,2858,4442,3254,4046,4396,3604,2812,2316,1920,1128,3504,4296,4692,4444,3652,2860,1919,1127,731,2315,335,1523,4691,3899,3107,2711,4295,3503]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_00123 : Swept d5_00123 := by
  change Visited (meet d5_00123) (angles d5_00123)
  refine advanceRoute [⟨65,[(3,4)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4)],noneNeeded⟩,
    ⟨55,[(2,4)],noneNeeded⟩,
    ⟨65,[(3,4),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[],⟨60,[],[0]⟩⟩,
    ⟨65,[(3,4),(2,3),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,2)],⟨60,[(2,3)],[0]⟩⟩,
    ⟨65,[(2,4),(1,2)],⟨50,[],[2]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4)],noneNeeded⟩,
    ⟨55,[(2,4),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,4)],⟨60,[(1,2)],[0]⟩⟩,
    ⟨65,[(3,4),(1,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(1,4)],⟨37,[],[63]⟩⟩,
    ⟨33,[(3,4),(2,3),(1,3)],noneNeeded⟩,
    ⟨33,[(2,4),(1,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,3),(1,2)],noneNeeded⟩,
    ⟨55,[(2,4),(1,3)],noneNeeded⟩,
    ⟨55,[(3,4),(2,4),(1,3)],⟨38,[(3,4),(2,4)],[4]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(2,4),(1,4)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4),(1,4)],noneNeeded⟩,
    ⟨55,[(1,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,3),(1,4)],⟨38,[(2,3),(1,2)],[4]⟩⟩,
    ⟨55,[(2,3),(1,4)],⟨40,[],[50]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(1,2),(0,1)],⟨63,[],[15,16,9,3,11,2]⟩⟩,
    ⟨65,[(3,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(2,3),(1,2),(0,1)],⟨62,[],[73,76,81,57,85,61,45,21]⟩⟩,
    ⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨41,[],[126,132,163,41,164,185,186,63,187,64,142]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],⟨41,[(2,3)],[142]⟩⟩,
    ⟨33,[(3,4),(2,3),(1,2),(0,1)],⟨44,[(3,4)],[66,67,47]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,2),(0,1)],⟨43,[(2,3)],[9]⟩⟩,
    ⟨54,[(2,4),(1,2),(0,1)],⟨44,[(3,4),(2,4)],[68,75,39,19]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,4),(0,2)],⟨62,[(1,2)],[80]⟩⟩,
    ⟨65,[(1,4),(0,2)],⟨41,[(1,2)],[143]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,3),(0,1)],⟨43,[(1,2)],[8]⟩⟩,
    ⟨65,[(2,3),(1,4),(0,2)],⟨47,[],[270]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(1,3),(0,1)],⟨45,[(3,4)],[115,19,117,14,158]⟩⟩,
    ⟨33,[(2,4),(1,3),(0,1)],⟨45,[(2,3)],[16,98,17,63,62,14,18,111,23]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,4),(1,3),(0,1)],⟨35,[],[755,756,835,762,757,834,775,14,812,844,902,931,985,245,163,958,191,210,957,218,237]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,4),(1,3),(0,2)],⟨45,[(3,4),(2,4)],[14]⟩⟩,
    ⟨54,[(3,4),(2,4),(1,4),(0,1)],⟨44,[(1,2)],[25,26,54,76]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(1,4),(0,2)],noneNeeded⟩,
    ⟨54,[(3,4),(1,4),(0,1)],⟨45,[(2,3),(1,3)],[15,138,42,62,61]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(1,4),(0,1)],⟨35,[(1,2)],[13,40,41,42,78,79,1000,225,720,227]⟩⟩,
    ⟨55,[(2,3),(1,4),(0,2)],⟨35,[(2,3),(1,2)],[1000]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,4),(0,3)],⟨45,[(1,2),(0,1)],[109,110,13,112,15,161,64,133,52,149,171,74,141,44,27,124,90,187,186,89,181]⟩⟩,
    ⟨34,[(3,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,4),(1,4),(0,3)],⟨48,[],[421,204,205,105,219,216,211,351,331,234,115,215,310,250,318,258,193,13]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,4),(1,4),(0,3)],⟨36,[],[1994,1210,2087,1691,1995,1599,2028,1632,1216,2098,2099,2124,1728,2125,1729,1743,2139,1369,1370,1531,1532,1318,2249,2250,2304,1908,2305,1909,2351,1955,2352,1956,2362,1966,2363,1967,2199,1803,2200,1804,2210,1814,2211,1815,1478,290,1479,291,2369,1973,2370,1974,2374,1978,2375,1979,1540,352]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,4),(1,3),(0,2)],⟨36,[(2,3)],[1200]⟩⟩,
    ⟨31,[(3,4),(2,3),(1,2),(0,1)],⟨46,[(3,4)],[312,219,281,314,313,125]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,3),(1,4),(0,3)],⟨45,[(2,3),(1,3),(0,1)],[111]⟩⟩,
    ⟨55,[(2,3),(1,4),(0,3)],⟨35,[(1,2),(0,1)],[12]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(1,4),(0,3)],⟨36,[(2,3),(1,3)],[3577]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_33334 : Swept d5_33334 := by
  change Visited (meet d5_33334) (angles d5_33334)
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_22444 : Swept d5_22444 := by
  change Visited (meet d5_22444) (angles d5_22444)
  exact allVisited (by decide +kernel)

theorem sweep_d5_22244 : Swept d5_22244 := by
  change Visited (meet d5_22244) (angles d5_22244)
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨34,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_23344 : Swept d5_23344 := by
  change Visited (meet d5_23344) (angles d5_23344)
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_01234 : Swept d5_01234 := by
  change Visited (meet d5_01234) (angles d5_01234)
  refine advanceRoute [⟨65,[(2,4),(1,2)],noneNeeded⟩,
    ⟨65,[(1,4)],noneNeeded⟩,
    ⟨55,[(2,3),(1,4)],noneNeeded⟩,
    ⟨65,[(2,4),(1,2),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨42,[],[4]⟩⟩,
    ⟨65,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨65,[(1,4),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(2,3),(1,4),(0,2)],noneNeeded⟩,
    ⟨33,[(3,4),(2,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨54,[(1,4),(0,1)],noneNeeded⟩,
    ⟨55,[(2,3),(1,4),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(1,4),(0,4)],noneNeeded⟩,
    ⟨65,[(2,4),(1,2),(0,4)],noneNeeded⟩,
    ⟨65,[(3,4),(2,3),(1,2),(0,4)],noneNeeded⟩,
    ⟨33,[(3,4),(2,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,4),(1,4),(0,3)],noneNeeded⟩,
    ⟨34,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨55,[(2,3),(1,4),(0,3)],noneNeeded⟩,
    ⟨55,[(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(3,4),(2,3),(1,4),(0,2)],noneNeeded⟩,
    ⟨55,[(2,3),(1,4),(0,4)],noneNeeded⟩,
    ⟨54,[(0,4)],noneNeeded⟩,
    ⟨55,[(3,4),(2,3),(1,2),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,4),(1,3),(0,4)],noneNeeded⟩,
    ⟨55,[(3,4),(1,3),(0,4)],noneNeeded⟩,
    ⟨51,[(2,3),(1,2),(0,4)],noneNeeded⟩,
    ⟨53,[(3,4),(2,4),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨52,[(1,4),(0,3)],noneNeeded⟩,
    ⟨64,[(2,3),(0,4)],noneNeeded⟩,
    ⟨64,[(2,3),(1,3),(0,4)],noneNeeded⟩,
    ⟨60,[(1,3),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_02224 : Swept d5_02224 := by
  change Visited (meet d5_02224) (angles d5_02224)
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2)],noneNeeded⟩,
    ⟨34,[(3,4),(2,3),(1,2)],noneNeeded⟩,
    ⟨65,[(3,4),(2,3),(1,2),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨39,[],[69]⟩⟩,
    ⟨33,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩,
    ⟨65,[(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,3),(1,2),(0,2)],noneNeeded⟩,
    ⟨33,[(3,4),(0,3)],noneNeeded⟩,
    ⟨31,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩,
    ⟨55,[(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(0,4)],noneNeeded⟩,
    ⟨51,[(0,4)],noneNeeded⟩,
    ⟨64,[(0,4)],noneNeeded⟩,
    ⟨61,[(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_11224 : Swept d5_11224 := by
  change Visited (meet d5_11224) (angles d5_11224)
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2)],noneNeeded⟩,
    ⟨65,[(1,4)],⟨39,[],[65]⟩⟩,
    ⟨34,[(3,4),(2,3),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(1,4)],noneNeeded⟩,
    ⟨65,[(3,4),(1,3),(0,2)],⟨58,[],[44]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨46,[],[281,325,139,232,46,365,179,306]⟩⟩,
    ⟨33,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(1,4),(0,2)],⟨46,[(1,2)],[46,267,76]⟩⟩,
    ⟨33,[(3,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨55,[(1,4),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(1,4),(0,1)],noneNeeded⟩,
    ⟨51,[(1,4),(0,1)],noneNeeded⟩,
    ⟨34,[(3,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,4),(1,4),(0,3)],⟨56,[],[101]⟩⟩,
    ⟨31,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(2,3),(1,4),(0,3)],noneNeeded⟩,
    ⟨51,[(2,4),(1,4),(0,2)],noneNeeded⟩,
    ⟨52,[(2,3),(1,4),(0,3)],noneNeeded⟩,
    ⟨53,[(3,4),(2,4),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨37,[(3,4),(2,4),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_11134 : Swept d5_11134 := by
  change Visited (meet d5_11134) (angles d5_11134)
  refine advanceRoute [⟨65,[(2,4),(1,2)],noneNeeded⟩,
    ⟨55,[(3,4),(2,4),(1,3)],noneNeeded⟩,
    ⟨30,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],⟨46,[],[167]⟩⟩,
    ⟨54,[(2,4),(1,2),(0,1)],noneNeeded⟩,
    ⟨33,[(3,4),(2,4),(1,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨53,[(3,4),(2,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨34,[(3,4),(2,4),(1,3),(0,2)],⟨56,[],[116,111]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨52,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨50,[(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_01124 : Swept d5_01124 := by
  change Visited (meet d5_01124) (angles d5_01124)
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2)],noneNeeded⟩,
    ⟨65,[(2,4),(1,2)],noneNeeded⟩,
    ⟨55,[(2,4),(1,2)],noneNeeded⟩,
    ⟨34,[(3,4),(2,3),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,4),(1,3)],noneNeeded⟩,
    ⟨52,[(3,4),(2,4),(1,3)],noneNeeded⟩,
    ⟨65,[(3,4),(2,3),(1,2),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(2,4),(1,2),(0,2)],⟨44,[],[54]⟩⟩,
    ⟨55,[(2,4),(1,2),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨45,[],[136,124,27,140,132,143,46]⟩⟩,
    ⟨65,[(3,4),(2,4),(1,3),(0,2)],⟨45,[(2,3)],[149]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,2),(0,1)],⟨42,[],[3]⟩⟩,
    ⟨54,[(2,4),(1,2),(0,1)],⟨42,[(2,3)],[4]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,4),(1,3),(0,1)],⟨39,[],[69,70,57,26]⟩⟩,
    ⟨55,[(3,4),(2,4),(1,3),(0,2)],⟨42,[(2,3),(1,2)],[5]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(2,4),(1,2),(0,1)],noneNeeded⟩,
    ⟨53,[(3,4),(2,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨65,[(1,4),(0,4)],⟨45,[(0,1)],[52]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,3),(1,2),(0,2)],noneNeeded⟩,
    ⟨55,[(3,4),(2,4),(1,3),(0,3)],⟨42,[(2,3),(0,1)],[5]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2),(0,4)],⟨48,[],[351]⟩⟩,
    ⟨33,[(3,4),(0,3)],⟨58,[],[44]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,4),(0,3)],⟨46,[],[325,352,161,298,179,174]⟩⟩,
    ⟨55,[(2,4),(1,2),(0,3)],⟨58,[(2,3)],[44]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(2,4),(0,2)],noneNeeded⟩,
    ⟨34,[(3,4),(2,4),(1,3),(0,2)],⟨46,[(2,3),(1,2)],[229,251]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[(3,4),(2,3),(1,2),(0,1)],⟨59,[],[18]⟩⟩,
    ⟨51,[(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨52,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨37,[(3,4),(2,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨55,[(1,4),(0,4)],noneNeeded⟩,
    ⟨55,[(2,3),(1,4),(0,4)],⟨39,[(0,1)],[62]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨52,[(3,4),(2,4),(1,3),(0,3)],noneNeeded⟩,
    ⟨54,[(0,4)],⟨46,[(1,2),(0,2)],[346,324,353]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,3),(1,2),(0,4)],⟨46,[(2,3),(1,2),(0,2)],[230,252]⟩⟩,
    ⟨51,[(0,4)],⟨59,[(0,1)],[15]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨53,[(3,4),(2,4),(0,3)],noneNeeded⟩,
    ⟨51,[(2,3),(1,2),(0,4)],⟨56,[],[98,94,99,111,101]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨52,[(2,4),(1,2),(0,3)],⟨59,[(2,3),(1,2),(0,1)],[17,15]⟩⟩,
    ⟨37,[(3,4),(2,4),(0,3)],noneNeeded⟩,
    ⟨50,[(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨64,[(0,4)],noneNeeded⟩,
    ⟨64,[(2,3),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_00112 : Swept d5_00112 := by
  change Visited (meet d5_00112) (angles d5_00112)
  refine advanceRoute [⟨65,[],noneNeeded⟩,
    ⟨65,[(3,4)],noneNeeded⟩,
    ⟨65,[(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,2)],⟨53,[],[34]⟩⟩,
    ⟨30,[],⟨51,[],[94,95,96,16]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2)],⟨51,[(3,4)],[96]⟩⟩,
    ⟨65,[(3,4),(2,4),(1,4)],⟨51,[(1,2)],[16]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(1,4)],noneNeeded⟩,
    ⟨65,[(1,3),(0,2)],noneNeeded⟩,
    ⟨30,[(1,2),(0,1)],⟨66,[],[40,41,43,28,4,45,46,38,31,7,26]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,3),(0,2)],⟨66,[(3,4)],[26]⟩⟩,
    ⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨32,[],[164,165,167,144,180,42,157,19,135]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,4),(0,2)],⟨66,[(2,3),(1,3)],[34]⟩⟩,
    ⟨65,[(1,4),(0,2)],⟨32,[(1,2)],[209]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

end Sheehan.Sheet
