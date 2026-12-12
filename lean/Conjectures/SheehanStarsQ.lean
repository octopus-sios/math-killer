import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_01333 : ∀ q, In d5_01333.main q → Spoke (entries catalogue) d5_01333.boundary d5_01333.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨23,[(3,4),(2,4)],[42,44,43,52,38,55]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(2,5),(1,2),(0,1)],[42,44,43,52,38,55]⟩,
    ⟨22,[(3,4),(2,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(2,5),(1,2)],[3]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨23,[(3,4)],[44,49,47,34,51,39]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(3,5),(2,3),(1,2),(0,1)],[44,49,47,34,51,39]⟩,
    ⟨22,[(3,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(3,5),(2,3),(1,2)],[3]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨23,[],[44,49,47,25,40,27]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(4,5),(3,4),(2,3),(1,2),(0,1)],[44,49,47,25,40,27]⟩,
    ⟨22,[],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(4,5),(3,4),(2,3),(1,2)],[3]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
