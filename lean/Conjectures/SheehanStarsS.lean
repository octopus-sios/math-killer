import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_00233 : ∀ q, In d5_00233.main q → Spoke (entries catalogue) d5_00233.boundary d5_00233.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨23,[(3,4),(2,4)],[46]⟩,
    ⟨53,[(2,5),(1,2),(0,1)],[46]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(0,1)],[0]⟩,
    ⟨55,[(3,5),(2,3),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4)],[0]⟩,
    ⟨55,[(3,5),(2,3),(1,2)],[1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨25,[(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(4,5),(3,4),(2,3),(1,2),(0,2)],[1]⟩,
    ⟨25,[],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(4,5),(3,4),(2,3),(1,2)],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_01133 : ∀ q, In d5_01133.main q → Spoke (entries catalogue) d5_01133.boundary d5_01133.d q := by
  apply jobs_suffice
  refine advance [⟨17,[(3,4),(2,4),(1,4),(0,4)],[7]⟩,
    noneNeeded,
    ⟨26,[(2,4),(1,4)],[3,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,4),(1,5),(0,1)],[3,4]⟩,
    ⟨26,[(3,4),(2,4),(1,4)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(1,5),(0,1)],[3]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨26,[(2,4)],[3,4]⟩,
    ⟨60,[(3,4),(2,5),(1,2),(0,1)],[3,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4)],[3]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[3]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨24,[(3,4)],[19,30,7,8,34,33,27,3,28,29]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨54,[(3,5),(2,3),(1,2),(0,1)],[19,30,7,8,34,33,27,3,28,29]⟩,
    ⟨25,[(3,4),(1,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(3,5),(1,3)],[1]⟩,
    ⟨25,[(3,4)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(3,5),(2,3),(1,2)],[1]⟩,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨24,[],[31,30,7,8,32,34,21,23,5,17]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨54,[(4,5),(3,4),(2,3),(1,2),(0,1)],[31,30,7,8,32,34,21,23,5,17]⟩,
    ⟨25,[(1,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(4,5),(3,4),(1,3)],[1]⟩,
    ⟨25,[],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(4,5),(3,4),(2,3),(1,2)],[1]⟩,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
