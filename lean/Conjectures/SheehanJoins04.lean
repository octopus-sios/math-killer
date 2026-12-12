import Conjectures.Sheehan.Rchunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem sweep_d5_12333 : Swept d5_12333 := by
  change Visited (meet d5_12333) (angles d5_12333)
  refine advanceRoute [⟨30,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(0,1)],⟨57,[],[23]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(1,2),(0,1)],⟨59,[],[16]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,4),(0,2)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,2),(0,4)],⟨56,[],[101,116]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(3,4),(2,3),(1,4),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(2,4),(1,3),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_22233 : Swept d5_22233 := by
  change Visited (meet d5_22233) (angles d5_22233)
  refine advanceRoute [⟨65,[(3,4),(2,4)],⟨57,[],[22]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,4),(1,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(2,3),(1,2),(0,1)],⟨56,[],[116,111,101,118,108,98]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],⟨56,[(3,4),(2,4)],[116]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨33,[(2,4),(1,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨34,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_02233 : Swept d5_02233 := by
  change Visited (meet d5_02233) (angles d5_02233)
  refine advanceRoute [⟨65,[(3,4),(2,4)],noneNeeded⟩,
    ⟨30,[],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,2)],noneNeeded⟩,
    ⟨33,[(2,4),(1,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(0,1)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,2),(0,2)],noneNeeded⟩,
    ⟨30,[(2,3),(1,2),(0,1)],⟨39,[],[70,57,26,33,50]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩,
    ⟨33,[(2,4),(1,3),(0,1)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,4),(0,4)],⟨58,[],[44]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(1,4),(0,4)],⟨46,[],[301,331,338,308]⟩⟩,
    ⟨33,[(2,4),(1,3),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(3,4),(2,3),(1,2),(0,4)],⟨49,[],[3057,2622,1666,1667,1377,652,72]⟩⟩,
    ⟨33,[(2,4),(0,3)],noneNeeded⟩,
    ⟨34,[(3,4),(2,4),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨54,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩,
    ⟨55,[(3,4),(2,3),(1,4),(0,4)],noneNeeded⟩,
    ⟨54,[(3,4),(0,4)],⟨56,[],[98,111,101]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨55,[(3,4),(2,3),(1,2),(0,4)],noneNeeded⟩,
    ⟨51,[(3,4),(2,3),(1,2),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_02334 : Swept d5_02334 := by
  change Visited (meet d5_02334) (angles d5_02334)
  refine advanceRoute [⟨65,[(1,4)],noneNeeded⟩,
    ⟨30,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩,
    ⟨65,[(1,4),(0,2)],noneNeeded⟩,
    ⟨65,[(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨65,[(2,4),(1,2),(0,4)],noneNeeded⟩,
    ⟨33,[(3,4),(2,4),(1,4),(0,3)],noneNeeded⟩,
    ⟨54,[(0,4)],noneNeeded⟩,
    ⟨55,[(3,4),(2,4),(1,3),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨64,[(2,3),(1,3),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_13334 : Swept d5_13334 := by
  change Visited (meet d5_13334) (angles d5_13334)
  refine advanceRoute [⟨30,[(3,4),(2,3),(1,2),(0,1)],noneNeeded⟩,
    ⟨65,[(1,4),(0,4)],noneNeeded⟩,
    ⟨54,[(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_03333 : Swept d5_03333 := by
  change Visited (meet d5_03333) (angles d5_03333)
  refine advanceRoute [⟨30,[],noneNeeded⟩,
    ⟨30,[(0,1)],noneNeeded⟩,
    ⟨65,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩,
    ⟨54,[(3,4),(2,4),(1,4),(0,4)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

end Sheehan.Sheet
