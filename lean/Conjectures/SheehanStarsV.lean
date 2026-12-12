import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_11134 : ∀ q, In d5_11134.main q → Spoke (entries catalogue) d5_11134.boundary d5_11134.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨28,[(3,4),(1,2),(0,2)],[0]⟩,
    ⟨64,[(3,5),(0,3)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4),(1,2)],[0]⟩,
    ⟨64,[(3,5),(1,3),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4)],[3]⟩,
    ⟨64,[(3,5),(2,3),(1,2),(0,1)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨24,[],[32,30,33]⟩,
    ⟨54,[(4,5),(3,4),(2,3),(1,2),(0,1)],[32,30,33]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_01124 : ∀ q, In d5_01124.main q → Spoke (entries catalogue) d5_01124.boundary d5_01124.d q := by
  apply jobs_suffice
  refine advance [⟨26,[(3,4),(2,4),(1,4)],[0]⟩,
    ⟨60,[(1,5),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4)],[0]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4),(1,2)],[0]⟩,
    ⟨64,[(3,5),(1,3),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4)],[0]⟩,
    ⟨64,[(3,5),(2,3),(1,2),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨29,[],[1]⟩,
    ⟨65,[(4,5),(3,4),(2,3),(1,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_00112 : ∀ q, In d5_00112.main q → Spoke (entries catalogue) d5_00112.boundary d5_00112.d q := by
  apply jobs_suffice
  refine advance [⟨21,[(3,4),(2,4),(1,4),(0,4)],[94]⟩,
    ⟨51,[(0,5)],[94]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(2,4),(1,4)],[94]⟩,
    ⟨51,[(1,5),(0,1)],[94]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(2,4)],[137]⟩,
    ⟨33,[(2,5),(1,2),(0,1)],[137]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨24,[(3,4),(2,4)],[32]⟩,
    ⟨54,[(2,5),(1,2),(0,1)],[32]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(2,4),(0,1)],[0]⟩,
    ⟨55,[(2,5),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(2,4)],[0]⟩,
    ⟨55,[(2,5),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4)],[137]⟩,
    ⟨33,[(3,5),(2,3),(1,2),(0,1)],[137]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨24,[(3,4)],[32]⟩,
    ⟨54,[(3,5),(2,3),(1,2),(0,1)],[32]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(0,1)],[0]⟩,
    ⟨55,[(3,5),(2,3),(1,2),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4)],[0]⟩,
    ⟨55,[(3,5),(2,3),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨12,[],[118]⟩,
    ⟨30,[(4,5),(3,4),(2,3),(1,2),(0,1)],[118]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[(2,3),(0,1)],[1]⟩,
    ⟨65,[(4,5),(2,4),(1,2),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[(2,3)],[1]⟩,
    ⟨65,[(4,5),(2,4),(1,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[(0,1)],[1]⟩,
    ⟨65,[(4,5),(3,4),(2,3),(1,2),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[],[1]⟩,
    ⟨65,[(4,5),(3,4),(2,3),(1,2)],[3]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
