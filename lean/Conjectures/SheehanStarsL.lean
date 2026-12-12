import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_03333 : ∀ q, In d5_03333.main q → Spoke (entries catalogue) d5_03333.boundary d5_03333.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    ⟨20,[(3,4),(2,4),(1,4)],[35,38]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(1,5),(0,1)],[35,38]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨20,[(3,4),(2,4)],[35,37]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(2,5),(1,2),(0,1)],[35,37]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨20,[(3,4)],[35,9]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(3,5),(2,3),(1,2),(0,1)],[35,9]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨20,[],[35,10]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(4,5),(3,4),(2,3),(1,2),(0,1)],[35,10]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
