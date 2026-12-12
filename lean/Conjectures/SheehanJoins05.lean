import Conjectures.Sheehan.Rchunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem sweep_d5_11233 : Swept d5_11233 := by
  change Visited (meet d5_11233) (angles d5_11233)
  refine advanceRoute [⟨65,[(3,4),(2,4)],noneNeeded⟩,
    ⟨30,[],⟨42,[],[5]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,2)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,4)],noneNeeded⟩,
    ⟨65,[(3,4),(1,4)],⟨39,[],[66]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,4),(1,3)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4),(1,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,3),(1,4)],noneNeeded⟩,
    ⟨30,[(1,2),(0,1)],⟨58,[],[46]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(2,3),(1,2),(0,1)],⟨46,[],[297,204,298,205,325,232,110,17,308,215,179,279,186,281,125,174,81,353,169,76]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],⟨46,[(3,4),(2,4)],[296]⟩⟩,
    ⟨65,[(3,4),(1,4),(0,2)],⟨46,[(1,2)],[46,322,365,187]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(2,3),(1,4),(0,2)],⟨49,[],[3118,1662,646,649,654,707,1407,1697,3258,2388]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4),(1,4),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(1,4),(0,1)],noneNeeded⟩,
    ⟨55,[(2,3),(1,4),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,4),(1,4),(0,3)],⟨56,[],[101,116]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,4),(1,3),(0,2)],⟨56,[(3,4),(2,4)],[101]⟩⟩,
    ⟨55,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(1,4),(0,3)],⟨56,[(3,4),(2,4),(1,4)],[116,111]⟩⟩,
    ⟨51,[(2,3),(1,4),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨53,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩,
    ⟨53,[(2,4),(1,4),(0,3)],noneNeeded⟩,
    ⟨52,[(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_12344 : Swept d5_12344 := by
  change Visited (meet d5_12344) (angles d5_12344)
  refine advanceRoute [⟨65,[(2,3),(1,4),(0,2)],noneNeeded⟩,
    ⟨65,[(3,4),(2,3),(1,2),(0,4)],noneNeeded⟩,
    ⟨55,[(3,4),(1,3),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_11244 : Swept d5_11244 := by
  change Visited (meet d5_11244) (angles d5_11244)
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨65,[(2,3),(1,4),(0,2)],noneNeeded⟩,
    ⟨55,[(2,3),(1,4),(0,2)],noneNeeded⟩,
    ⟨34,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(1,4),(0,3)],noneNeeded⟩,
    ⟨52,[(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_11334 : Swept d5_11334 := by
  change Visited (meet d5_11334) (angles d5_11334)
  refine advanceRoute [⟨65,[(1,4)],noneNeeded⟩,
    ⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨57,[],[23]⟩⟩,
    ⟨65,[(1,4),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(1,4),(0,1)],noneNeeded⟩,
    ⟨33,[(3,4),(2,4),(1,4),(0,3)],noneNeeded⟩,
    ⟨55,[(2,3),(1,4),(0,3)],noneNeeded⟩,
    ⟨53,[(3,4),(2,4),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_12234 : Swept d5_12234 := by
  change Visited (meet d5_12234) (angles d5_12234)
  refine advanceRoute [⟨65,[(2,4),(1,2)],noneNeeded⟩,
    ⟨65,[(2,4),(1,2),(0,2)],noneNeeded⟩,
    ⟨30,[(3,4),(2,3),(1,2),(0,1)],⟨59,[],[16,19,18]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],⟨59,[(2,3)],[15]⟩⟩,
    ⟨33,[(3,4),(2,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨65,[(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2),(0,4)],⟨56,[],[98,111,101]⟩⟩,
    ⟨33,[(3,4),(2,4),(0,3)],noneNeeded⟩,
    ⟨34,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(2,3),(1,4),(0,4)],noneNeeded⟩,
    ⟨54,[(0,4)],noneNeeded⟩,
    ⟨55,[(3,4),(2,3),(1,2),(0,4)],noneNeeded⟩,
    ⟨51,[(2,3),(1,2),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_22334 : Swept d5_22334 := by
  change Visited (meet d5_22334) (angles d5_22334)
  refine advanceRoute [⟨65,[(1,4)],noneNeeded⟩,
    ⟨30,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩,
    ⟨65,[(1,4),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,4),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

end Sheehan.Sheet
