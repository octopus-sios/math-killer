import Conjectures.Sheehan.Rchunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem sweep_d5_11123 : Swept d5_11123 := by
  change Visited (meet d5_11123) (angles d5_11123)
  refine advanceRoute [⟨65,[(3,4)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4)],noneNeeded⟩,
    ⟨55,[(2,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[],⟨45,[],[124,27,141,44]⟩⟩,
    ⟨65,[(3,4),(2,3),(1,2)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(2,4),(1,2)],⟨35,[],[1089,843]⟩⟩,
    ⟨33,[(3,4),(2,3)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(2,4),(1,2)],noneNeeded⟩,
    ⟨33,[(2,4),(1,3)],⟨39,[],[66]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,3),(1,2)],⟨39,[(3,4)],[66]⟩⟩,
    ⟨55,[(2,4),(1,3)],noneNeeded⟩,
    ⟨55,[(3,4),(2,4),(1,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(2,4),(1,2)],noneNeeded⟩,
    ⟨53,[(2,4),(1,3)],noneNeeded⟩,
    ⟨52,[(3,4),(2,4),(1,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(2,3),(1,2),(0,1)],⟨48,[],[328,348,208]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨36,[],[4406,3614,2822,4407,3219,4011,2090,1298,506,2130,1734,942,2128,1732,1336,940,148,544,2091,1299,507,4470,3678,2886,2131,1339,547]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],⟨36,[(2,3)],[2094,2885,3281]⟩⟩,
    ⟨33,[(3,4),(2,3),(1,2),(0,1)],⟨46,[(3,4)],[325]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,2),(0,1)],⟨58,[(2,3)],[44]⟩⟩,
    ⟨54,[(2,4),(1,2),(0,1)],⟨46,[(3,4),(2,4)],[325,232]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,4),(1,3),(0,1)],⟨46,[(2,3),(1,2)],[19]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,4),(1,3),(0,1)],⟨49,[],[3352,1595,795,1520,3052,2762,1407,102,2967,2966,827,1552,2969]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,4),(1,3),(0,2)],⟨46,[(3,4),(2,4),(1,2)],[355,261]⟩⟩,
    ⟨51,[(2,4),(1,2),(0,1)],noneNeeded⟩,
    ⟨53,[(2,4),(1,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨53,[(3,4),(2,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨34,[(3,4),(2,4),(1,3),(0,2)],⟨49,[(2,3),(1,2),(0,1)],[1517,792,2097]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[(3,4),(2,3),(1,2),(0,1)],⟨56,[(3,4)],[116,111]⟩⟩,
    ⟨51,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(2,4),(1,3),(0,2)],⟨56,[(3,4),(2,4)],[101,116,111,108,98]⟩⟩,
    ⟨52,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨37,[(3,4),(2,4),(1,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨50,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨50,[(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_22222 : Swept d5_22222 := by
  change Visited (meet d5_22222) (angles d5_22222)
  refine advanceRoute [⟨65,[],noneNeeded⟩,
    ⟨34,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[],⟨49,[],[3342,2472,3052,2762,3410,2540,1670,3265,2395,2105,1525,2975,1235,655,800,365,3401,791,2531,356,1661,646,3256,1516,2386,1226,2966,2096,3404,794,2534,359,1664,649,3259,1519,2389,1229,2969,2099]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

end Sheehan.Sheet
