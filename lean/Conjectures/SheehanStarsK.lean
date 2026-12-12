import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_02233 : ∀ q, In d5_02233.main q → Spoke (entries catalogue) d5_02233.boundary d5_02233.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    ⟨20,[(3,4),(2,4),(1,4)],[35,9,23,2,20]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(1,5),(0,1)],[35,9,23,2,20]⟩,
    ⟨26,[(2,4),(1,4)],[0,1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,4),(1,5),(0,1)],[0,1]⟩,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(1,4)],[0,1]⟩,
    ⟨60,[(1,5),(0,1)],[0,1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨20,[(3,4),(2,4)],[35,31,37,9,32]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(2,5),(1,2),(0,1)],[35,31,37,9,32]⟩,
    ⟨26,[(2,4)],[0,1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,4),(2,5),(1,2),(0,1)],[0,1]⟩,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4)],[0,1]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[0,1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4)],[80,1,5,6,82,89,85,19,97,100,94,17,11,37,38,103,127,114,16,29,44,131,69,70,95,96,126,147,159,135]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,5),(2,3),(1,2),(0,1)],[80,1,5,6,82,89,85,19,97,100,94,17,11,37,38,103,127,114,16,29,44,131,69,70,95,96,126,147,159,135]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(3,4),(1,2)],[1]⟩,
    ⟨52,[(3,5),(1,3)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(3,4)],[1]⟩,
    ⟨52,[(3,5),(2,3),(1,2)],[3]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[],[80,1,85,86,82,89,5,17,100,116,129,19,97,104,11,20,103,114,38,32,113,51,111,33,120,126,130,76,159]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,4),(2,3),(1,2),(0,1)],[80,1,85,86,82,89,5,17,100,116,129,19,97,104,11,20,103,114,38,32,113,51,111,33,120,126,130,76,159]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(1,2)],[1]⟩,
    ⟨52,[(4,5),(3,4),(1,3)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[],[1]⟩,
    ⟨52,[(4,5),(3,4),(2,3),(1,2)],[3]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_02334 : ∀ q, In d5_02334.main q → Spoke (entries catalogue) d5_02334.boundary d5_02334.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨26,[(3,4),(2,4)],[0,1]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[0,1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4)],[0,1]⟩,
    ⟨60,[(3,5),(2,3),(1,2),(0,1)],[0,1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨22,[],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(4,5),(3,4),(2,3),(1,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_13334 : ∀ q, In d5_13334.main q → Spoke (entries catalogue) d5_13334.boundary d5_13334.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    ⟨18,[(3,4),(2,4),(1,4)],[7,8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(1,5),(0,1)],[4]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨18,[(3,4),(2,4)],[7]⟩,
    ⟨38,[(2,5),(1,2),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4)],[7]⟩,
    ⟨38,[(3,5),(2,3),(1,2),(0,1)],[4]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨20,[],[35,36,37,38,40]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(4,5),(3,4),(2,3),(1,2),(0,1)],[35,36,37,38,40]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
