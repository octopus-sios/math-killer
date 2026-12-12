import Conjectures.Sheehan.Rchunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem sweep_d2_22 : Swept d2_22 := by
  change Visited (meet d2_22) (angles d2_22)
  refine advanceRoute [⟨6,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d3_222 : Swept d3_222 := by
  change Visited (meet d3_222) (angles d3_222)
  refine advanceRoute [⟨11,[],noneNeeded⟩,
    ⟨7,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d3_233 : Swept d3_233 := by
  change Visited (meet d3_233) (angles d3_233)
  refine advanceRoute [⟨11,[(1,2),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d3_123 : Swept d3_123 := by
  change Visited (meet d3_123) (angles d3_123)
  refine advanceRoute [⟨11,[(1,2)],noneNeeded⟩,
    ⟨11,[(1,2),(0,2)],noneNeeded⟩,
    ⟨9,[(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d3_224 : Swept d3_224 := by
  change Visited (meet d3_224) (angles d3_224)
  exact allVisited (by decide +kernel)

theorem sweep_d3_112 : Swept d3_112 := by
  change Visited (meet d3_112) (angles d3_112)
  refine advanceRoute [⟨11,[],noneNeeded⟩,
    ⟨11,[(1,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_1111 : Swept d4_1111 := by
  change Visited (meet d4_1111) (angles d4_1111)
  refine advanceRoute [⟨12,[],⟨13,[],[667,674,680,506,622,477,651,303,683,480,509,654,625,306,682,508,653,479,624,305,247,537,421,595,392,566,681,449,623,391,565,217]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_2222 : Swept d4_2222 := by
  change Visited (meet d4_2222) (angles d4_2222)
  refine advanceRoute [⟨29,[],⟨18,[],[10]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨15,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨12,[],⟨19,[],[93,89,81]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨13,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_1122 : Swept d4_1122 := by
  change Visited (meet d4_1122) (angles d4_1122)
  refine advanceRoute [⟨29,[],⟨26,[],[0]⟩⟩,
    ⟨29,[(2,3),(1,3)],⟨20,[],[35]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(1,2),(0,1)],⟨27,[],[32]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨12,[],⟨16,[],[174,176,118,181,196,138,175,117,219,161,194,223,107,198]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[],⟨17,[],[6]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(1,3),(0,1)],⟨16,[(1,2)],[22,23,117,165]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[(1,2)],⟨18,[],[6]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[(1,3),(0,2)],⟨19,[],[81]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_0222 : Swept d4_0222 := by
  change Visited (meet d4_0222) (angles d4_0222)
  refine advanceRoute [⟨29,[],noneNeeded⟩,
    ⟨15,[],noneNeeded⟩,
    ⟨29,[(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨12,[],⟨20,[],[35]⟩⟩,
    ⟨14,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(1,3),(0,3)],⟨16,[],[198]⟩⟩,
    ⟨15,[(0,1)],⟨17,[],[6]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[(1,2),(0,2)],⟨18,[],[7]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_2233 : Swept d4_2233 := by
  change Visited (meet d4_2233) (angles d4_2233)
  refine advanceRoute [⟨29,[(2,3),(1,3)],noneNeeded⟩,
    ⟨12,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(1,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_2244 : Swept d4_2244 := by
  change Visited (meet d4_2244) (angles d4_2244)
  exact allVisited (by decide +kernel)

theorem sweep_d4_2334 : Swept d4_2334 := by
  change Visited (meet d4_2334) (angles d4_2334)
  refine advanceRoute [⟨29,[(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_3333 : Swept d4_3333 := by
  change Visited (meet d4_3333) (angles d4_3333)
  refine advanceRoute [⟨12,[],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_1333 : Swept d4_1333 := by
  change Visited (meet d4_1333) (angles d4_1333)
  refine advanceRoute [⟨12,[],noneNeeded⟩,
    ⟨29,[(2,3),(1,3),(0,3)],noneNeeded⟩,
    ⟨24,[(2,3),(1,3),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_1223 : Swept d4_1223 := by
  change Visited (meet d4_1223) (angles d4_1223)
  refine advanceRoute [⟨29,[(2,3)],noneNeeded⟩,
    ⟨29,[(2,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨12,[],⟨18,[],[9,11,10]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(1,2),(0,1)],⟨18,[(2,3)],[7]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[(2,3),(1,2)],noneNeeded⟩,
    ⟨29,[(2,3),(1,3),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(0,3)],⟨19,[],[89]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[(2,3),(1,2),(0,2)],noneNeeded⟩,
    ⟨15,[(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨25,[(1,3),(0,3)],noneNeeded⟩,
    ⟨24,[(2,3),(1,3),(0,3)],noneNeeded⟩,
    ⟨25,[(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨21,[(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_0233 : Swept d4_0233 := by
  change Visited (meet d4_0233) (angles d4_0233)
  refine advanceRoute [⟨29,[(2,3),(1,3)],noneNeeded⟩,
    ⟨12,[],noneNeeded⟩,
    ⟨29,[(2,3),(1,3),(0,1)],noneNeeded⟩,
    ⟨29,[(2,3),(1,3),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(0,3)],⟨18,[],[7]⟩⟩,
    ⟨14,[(1,3),(0,2)],noneNeeded⟩,
    ⟨24,[(2,3),(1,3),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨25,[(2,3),(1,2),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_1133 : Swept d4_1133 := by
  change Visited (meet d4_1133) (angles d4_1133)
  refine advanceRoute [⟨29,[(2,3),(1,3)],noneNeeded⟩,
    ⟨12,[],⟨17,[],[7]⟩⟩,
    ⟨29,[(2,3),(1,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨24,[(2,3),(1,3)],noneNeeded⟩,
    ⟨14,[(1,3),(0,2)],noneNeeded⟩,
    ⟨25,[(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨23,[(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_1113 : Swept d4_1113 := by
  change Visited (meet d4_1113) (angles d4_1113)
  refine advanceRoute [⟨29,[(2,3)],⟨26,[],[0]⟩⟩,
    ⟨12,[],⟨27,[],[32,31]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(1,2),(0,1)],⟨16,[],[79,85]⟩⟩,
    ⟨24,[(2,3)],⟨17,[],[6]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[(2,3),(1,2)],⟨18,[],[7]⟩⟩,
    ⟨15,[(2,3),(1,2),(0,1)],⟨19,[],[93]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_0123 : Swept d4_0123 := by
  change Visited (meet d4_0123) (angles d4_0123)
  refine advanceRoute [⟨29,[(2,3)],noneNeeded⟩,
    ⟨29,[(2,3),(1,3)],noneNeeded⟩,
    ⟨25,[(1,3)],noneNeeded⟩,
    ⟨29,[(2,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨12,[],⟨26,[],[0]⟩⟩,
    ⟨29,[(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(1,3),(0,1)],⟨26,[(1,2)],[0]⟩⟩,
    ⟨29,[(1,3),(0,1)],⟨20,[],[2]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨14,[(2,3),(1,2)],noneNeeded⟩,
    ⟨24,[(2,3),(1,3)],noneNeeded⟩,
    ⟨25,[(1,3),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(1,3),(0,3)],⟨26,[(0,1)],[0]⟩⟩,
    ⟨29,[(2,3),(0,3)],⟨27,[],[32]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(0,3)],⟨16,[],[83]⟩⟩,
    ⟨14,[(2,3),(1,2),(0,2)],noneNeeded⟩,
    ⟨14,[(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨15,[(2,3),(1,2),(0,1)],noneNeeded⟩,
    ⟨25,[(1,3),(0,2)],⟨17,[(1,2)],[6]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨25,[(2,3),(1,3),(0,2)],⟨18,[(2,3),(1,3)],[7]⟩⟩,
    ⟨25,[(1,3),(0,3)],noneNeeded⟩,
    ⟨24,[(2,3),(1,3),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨25,[(0,3)],noneNeeded⟩,
    ⟨25,[(2,3),(1,2),(0,3)],⟨18,[(1,2),(0,1)],[7]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨25,[(1,2),(0,3)],⟨19,[],[50]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_1234 : Swept d4_1234 := by
  change Visited (meet d4_1234) (angles d4_1234)
  refine advanceRoute [⟨29,[(1,3),(0,1)],noneNeeded⟩,
    ⟨29,[(0,3)],noneNeeded⟩,
    ⟨25,[(1,2),(0,3)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_2224 : Swept d4_2224 := by
  change Visited (meet d4_2224) (angles d4_2224)
  refine advanceRoute [⟨29,[(2,3),(1,2),(0,1)],noneNeeded⟩,
    ⟨15,[(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_1124 : Swept d4_1124 := by
  change Visited (meet d4_1124) (angles d4_1124)
  refine advanceRoute [⟨29,[(2,3),(1,2),(0,1)],noneNeeded⟩,
    ⟨29,[(1,3),(0,1)],noneNeeded⟩,
    ⟨25,[(1,3),(0,1)],noneNeeded⟩,
    ⟨15,[(2,3),(1,2),(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨25,[(2,3),(1,3),(0,2)],noneNeeded⟩,
    ⟨22,[(2,3),(1,3),(0,2)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d4_0112 : Swept d4_0112 := by
  change Visited (meet d4_0112) (angles d4_0112)
  refine advanceRoute [⟨29,[],noneNeeded⟩,
    ⟨29,[(2,3)],noneNeeded⟩,
    ⟨29,[(0,1)],noneNeeded⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(0,1)],⟨23,[],[34]⟩⟩,
    ⟨12,[],⟨21,[],[94,95,96,16]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(2,3),(1,2),(0,1)],⟨21,[(2,3)],[96]⟩⟩,
    ⟨29,[(2,3),(1,3),(0,3)],⟨21,[(0,1)],[16]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨29,[(0,3)],⟨13,[],[501]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

theorem sweep_d5_01111 : Swept d5_01111 := by
  change Visited (meet d5_01111) (angles d5_01111)
  refine advanceRoute [⟨30,[],⟨31,[],[414,419,422,314,386,296,404,188,425,299,317,407,389,191,424,316,406,298,388,190,154,334,262,370,244,352,423,279,387,243,351,135]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advanceRoute [⟨30,[(0,1)],⟨32,[],[253,254,231,258,235,143,166,189,212,264,241,172,149,218,195,260,168,214,191,237,145,265,173,81,58,242,150,261,169,215,192,238,146,266,174,220,128,36,82,59,13,243,197,151,105,268,176,84,61,245,153,262,170,216,124,32,78,101,193,55,239,9,147,267,175,221,129,37,83,244,198,60,152,106,14,270,178,201,247,224,155,274,182,251,159,21,205,67,113,228,44,136,90,275,183,45,229,91,137,206,114,22,160,68,252,263,171,240,56,148,79,269,177,85,62,154,246,271,133,225]⟩⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact allVisited (by decide +kernel)

end Sheehan.Sheet
