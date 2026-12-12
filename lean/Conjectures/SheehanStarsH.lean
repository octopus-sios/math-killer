import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_00222 : ∀ q, In d5_00222.main q → Spoke (entries catalogue) d5_00222.boundary d5_00222.d q := by
  apply jobs_suffice
  refine advance [⟨20,[(3,4),(2,4),(1,4),(0,4)],[35]⟩,
    ⟨50,[(0,5)],[35]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[(3,4),(2,4),(1,4)],[35]⟩,
    ⟨50,[(1,5),(0,1)],[35]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(2,4)],[137]⟩,
    ⟨33,[(2,5),(1,2),(0,1)],[137]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(2,4),(0,1)],[0]⟩,
    ⟨55,[(3,4),(2,5),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(2,4)],[0]⟩,
    ⟨55,[(3,4),(2,5),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(2,4),(0,1)],[0]⟩,
    ⟨55,[(2,5),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(2,4)],[0]⟩,
    ⟨55,[(2,5),(1,2)],[1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨14,[(3,4)],[137]⟩,
    ⟨33,[(3,5),(2,3),(1,2),(0,1)],[137]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(2,3),(0,1)],[0]⟩,
    ⟨55,[(4,5),(3,5),(2,4),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(2,3)],[0]⟩,
    ⟨55,[(4,5),(3,5),(2,4),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(0,1)],[0]⟩,
    ⟨55,[(3,5),(2,3),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4)],[0]⟩,
    ⟨55,[(3,5),(2,3),(1,2)],[1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨14,[],[137]⟩,
    ⟨33,[(4,5),(3,4),(2,3),(1,2),(0,1)],[137]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(2,3),(0,1)],[0]⟩,
    ⟨55,[(4,5),(2,4),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(2,3)],[0]⟩,
    ⟨55,[(4,5),(2,4),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(0,1)],[0]⟩,
    ⟨55,[(4,5),(3,4),(2,3),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[],[0]⟩,
    ⟨55,[(4,5),(3,4),(2,3),(1,2)],[1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
