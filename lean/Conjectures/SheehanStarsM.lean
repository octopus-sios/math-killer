import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_11233 : ∀ q, In d5_11233.main q → Spoke (entries catalogue) d5_11233.boundary d5_11233.d q := by
  apply jobs_suffice
  refine advance [⟨18,[(2,4),(1,4),(0,4)],[9,7]⟩,
    ⟨38,[(3,4),(0,5)],[4,5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(1,4),(0,4)],[9,7]⟩,
    ⟨38,[(0,5)],[4,5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨17,[(3,4),(2,4),(1,4),(0,4)],[7]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(2,4),(1,4)],[7]⟩,
    ⟨38,[(3,4),(1,5),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(1,4)],[7]⟩,
    ⟨38,[(1,5),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨17,[(3,4),(2,4),(1,4)],[6]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4)],[177,174,181,66,159,117,30,211,22,198,199,201,213,219,225,226]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(2,5),(1,2),(0,1)],[134,132,138,51,121,89,161,151,152,163,167,170]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(2,4),(0,1)],[0]⟩,
    ⟨60,[(3,4),(2,5),(0,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(2,4)],[2]⟩,
    ⟨60,[(3,4),(2,5),(1,2),(0,1)],[2]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(0,1)],[0,4]⟩,
    ⟨60,[(2,5),(0,2)],[0,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4)],[2,4]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[2,4]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(0,1)],[1,85,5,7,80,84,6,116,11,97,94,16,96,98,118,38,95,23,26,103,146,123]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,5),(2,3),(0,2)],[1,85,5,7,80,84,6,116,11,97,94,16,96,98,118,38,95,23,26,103,146,123]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4)],[81,85,89,80,82,7,99,20,11,94,97,134,96,38,91,16,68,95,32,150,123,133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,5),(2,3),(1,2),(0,1)],[81,85,89,80,82,7,99,20,11,94,97,134,96,38,91,16,68,95,32,150,123,133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨23,[(3,4)],[15,44,42,46,17,36,34,53]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(3,5),(2,3),(1,2),(0,1)],[15,44,42,46,17,36,34,53]⟩,
    ⟨28,[(3,4)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨64,[(3,5),(2,3),(1,2),(0,1)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(0,1)],[1,85,5,80,84,22,87,19,49,116,100,94,17,97,38,146,124,126,149,147,44,45,123,135]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,4),(2,3),(0,2)],[1,85,5,80,84,22,87,19,49,116,100,94,17,97,38,146,124,126,149,147,44,45,123,135]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[],[81,85,80,7,87,82,19,99,11,20,38,97,98,100,17,108,114,113,131,119,32,68,26,27,123,45]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,4),(2,3),(1,2),(0,1)],[81,85,80,7,87,82,19,99,11,20,38,97,98,100,17,108,114,113,131,119,32,68,26,27,123,45]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨23,[],[15,43,44,42,46,50,17,36,45,52]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(4,5),(3,4),(2,3),(1,2),(0,1)],[15,43,44,42,46,50,17,36,45,52]⟩,
    ⟨28,[],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨64,[(4,5),(3,4),(2,3),(1,2),(0,1)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_12344 : ∀ q, In d5_12344.main q → Spoke (entries catalogue) d5_12344.boundary d5_12344.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    ⟨17,[(3,4),(2,4)],[6]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    ⟨26,[(3,4)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,5),(2,3),(1,2),(0,1)],[0]⟩,
    ⟨26,[],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(4,5),(3,4),(2,3),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_11244 : ∀ q, In d5_11244.main q → Spoke (entries catalogue) d5_11244.boundary d5_11244.d q := by
  apply jobs_suffice
  refine advance [⟨17,[(3,4),(2,4)],[6]⟩,
    noneNeeded,
    ⟨28,[(3,4)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨64,[(3,5),(2,3),(1,2),(0,1)],[3]⟩,
    ⟨28,[],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨64,[(4,5),(3,4),(2,3),(1,2),(0,1)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
