import Conjectures.Sheehan.Rchunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem sweep_d5_12223 : Swept d5_12223 := by
  change Visited (meet d5_12223) (angles d5_12223)
  refine advanceRoute [⟨65,[(3,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[],⟨39,[],[69,70,31,65,52,26]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2)],⟨39,[(3,4)],[66,50]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,3),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,2),(0,2)],⟨58,[],[44]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(0,1)],⟨46,[],[232,46,205,19,322,215,297,325,139,296,110,308,122,187,279,93,281,306]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2),(0,2)],⟨46,[(3,4)],[232,19,322,86,297,281]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨49,[],[3335,3190,2900,2192,1032,1902,3342,3052,2762,2472,3405,3260,3115,2680,2970,2825,1599,2469,1309,2324,2179,1744,1085,1810,2245,3401,3256,2966,2103,1958,1523,537,827,972,1552,1987,2132,2541,2396,1236,3404,3259,2969,3402,3257,2967,3409,3264,2974,3462,3317,3027,2533,2388,1373,213,68,1228]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,4),(0,4)],⟨46,[(1,2),(0,2)],[322]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(1,4),(0,4)],⟨49,[(0,1)],[2245,1665,3190,2712,2857,2472,3410,792]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,3),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,3),(1,2),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(0,3)],⟨56,[(3,4)],[116,111,101,118,108]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(2,4),(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(0,4)],⟨56,[(3,4),(2,4),(1,4),(0,4)],[116,111,101]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨51,[(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_22224 : Swept d5_22224 := by
  change Visited (meet d5_22224) (angles d5_22224)
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2)],noneNeeded⟩,
    ⟨34,[(3,4),(2,3),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨56,[],[116,111,101]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨31,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_23333 : Swept d5_23333 := by
  change Visited (meet d5_23333) (angles d5_23333)
  refine advanceRoute [⟨30,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_01333 : Swept d5_01333 := by
  change Visited (meet d5_01333) (angles d5_01333)
  refine advanceRoute [⟨30,[],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,4)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4),(1,4)],noneNeeded⟩,
    ⟨30,[(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(1,2),(0,1)],⟨42,[],[4]⟩⟩,
    ⟨65,[(3,4),(1,4),(0,2)],⟨39,[],[70]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,4),(0,1)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,2),(0,4)],⟨46,[],[325,139]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩,
    ⟨55,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(2,4),(1,3),(0,4)],⟨56,[],[101,108,98]⟩⟩,
    ⟨53,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

end Sheehan.Sheet
