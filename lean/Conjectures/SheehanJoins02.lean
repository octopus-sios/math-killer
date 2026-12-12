import Conjectures.Sheehan.Rchunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem sweep_d5_02222 : Swept d5_02222 := by
  change Visited (meet d5_02222) (angles d5_02222)
  refine advanceRoute [⟨65,[],noneNeeded⟩,
    ⟨34,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[],⟨40,[],[93,89,81]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(1,2),(0,2)],⟨45,[],[97,109,124]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(0,1)],⟨35,[],[1238,744,250,1239,498,992,1235,1237,743,990,1240,746,252,5,499,993,1253,759,265,1236,495,989,1244,750,997,1285,1263,769,275,1262,521,1015,1266,772,1019,1341,847,1094,1342,848,1095,601,107,354,1286,792,1343,849,1096,1364,1117,623,1308,814,320,73,567,1061,1301,807,313,66,560,1054,1359,618,1112,1250,756,509,1344,850,356,109,603,1097,1441,700,1194,1346,852,1099,605,111,358,1353,859,1106,1247,753,506,259,1000,12,1345,851,1098,604,110,357,1293,305,799,58,552,1046,1362,868,1115,1312,818,324,77,571,1065,1307,813,1060,1347,853,606,359,1100,112,1248,754,260,507,13,1001,1361,867,1114,620,126,373,1306,812,318,1296,308,802,61,555,1049,1440,452,946,205,1193,699,1442,948,1195,1360,866,1113]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(0,1)],⟨42,[],[3]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,4),(0,4)],⟨36,[],[4358,4012,1636,3220,844,4410,3981,3972,1596,4407,4409,2033,3617,1241,4479,3687,1311,2103,4477,2101,1309,3685,4465,4478,2102,4480,2104,3688,1312,4481,2105,1313,3689]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(1,2),(0,2)],⟨58,[],[44]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,3),(1,3),(0,3)],⟨46,[],[310,331,193,7,318,336,187,280,308,325,298,112]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[(0,1)],⟨57,[],[22]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_11222 : Swept d5_11222 := by
  change Visited (meet d5_11222) (angles d5_11222)
  refine advanceRoute [⟨65,[],⟨44,[],[73]⟩⟩,
    ⟨34,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(1,2)],⟨45,[],[141]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[],⟨35,[],[1235,1285,1359,618,1112,1286,792,298,1336,348,842,101,595,1089,1360,866,1113,1337,349,843,102,1090,596]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,4)],⟨35,[(1,2)],[298,1285,843,1337,1090,596]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(1,2)],⟨42,[(1,2)],[4]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,3),(1,3)],⟨39,[],[31,57,65]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[],noneNeeded⟩,
    ⟨55,[(3,4),(2,4),(1,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,4)],⟨39,[(3,4),(2,4),(1,4)],[69]⟩⟩,
    ⟨51,[(3,4),(2,4),(1,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(1,3),(0,2)],⟨48,[],[428]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(1,2),(0,1)],⟨36,[],[4356,4405,4009,3217,4502,3710,2918,4503,2127,4107,1731,3711,1335,2523,147,939,543,3315,2919,4406,2030,3219,3614,1238,2822,446,4407,4011,3277,4516,4120,1744,2140,3328,952,3724,1348,2932,556,2536,160,4470,2094,4517,2141,4121,1745,3725,1349,3329,953,2537,161,2933,557,3677,2489,4518,4122,3726,2538,3330,2934,3676,1300,4504,4108,2128,1732,4519,4123,3727,2539,2143,1747,3331,2935,1351,163,955,559,4520,4124,3728,2540,3332,2936,2884,508,3280,904,4506,2130,4110,1734,4507,2131]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(1,2),(0,1)],⟨58,[],[46]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,4),(0,2)],⟨36,[(2,3),(1,3)],[446,2882,2886,4407,2920,2524,2883,3318,4110,2923,3219,4011,510,2884,2488]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,3),(1,3),(0,1)],⟨46,[(1,2)],[139,203,204,29,365,179,0,281]⟩⟩,
    ⟨55,[(3,4),(1,4),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,4),(0,1)],⟨46,[(3,4),(2,4),(1,4)],[232,46,325,139,281,360,174,306]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(3,4),(2,4),(1,4),(0,1)],⟨57,[(1,2)],[23]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(1,3),(0,2)],⟨46,[(1,3),(0,2)],[297,281]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,4),(0,3)],⟨49,[(1,2),(0,1)],[1595,3352,2759,2904,2100,2970,1955,2825,3052,2762,1523,1233,2099,2969,2104,2974,2157,3027,3002,2132,2857,1987]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,3),(1,4),(0,3)],⟨46,[(3,4),(1,4),(0,2)],[322,281,353]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(3,4),(1,4),(0,2)],⟨59,[(2,3),(1,3),(0,1)],[16]⟩⟩,
    ⟨52,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨53,[(3,4),(2,3),(1,4),(0,3)],⟨59,[(3,4),(2,3),(1,4),(0,3)],[19,16]⟩⟩,
    ⟨37,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

end Sheehan.Sheet
