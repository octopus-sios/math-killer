import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_11123 : ∀ q, In d5_11123.main q → Spoke (entries catalogue) d5_11123.boundary d5_11123.d q := by
  apply jobs_suffice
  refine advance [⟨16,[(3,4),(2,4),(1,4),(0,4)],[196,117,138,107]⟩,
    ⟨37,[(0,5)],[149,89]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[(3,4),(2,4),(1,4),(0,4)],[32]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(1,4),(0,4)],[0]⟩,
    ⟨60,[(0,5)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4),(1,4)],[196,181,201]⟩,
    ⟨37,[(1,5),(0,1)],[149,138,152]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[(3,4),(2,4),(1,4)],[32]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(1,4)],[0]⟩,
    ⟨60,[(1,5),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4)],[175,181]⟩,
    ⟨37,[(2,5),(1,2),(0,1)],[133,138]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(1,2),(0,1)],[89,114,135,3,96]⟩,
    ⟨51,[(3,5),(2,3),(1,3),(0,2)],[89,114,135,3,96]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(0,1)],[85,80,94,123,44]⟩,
    ⟨51,[(3,5),(2,3),(0,2)],[85,80,94,123,44]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4)],[85,80,11,123,16]⟩,
    ⟨51,[(3,5),(2,3),(1,2),(0,1)],[85,80,11,123,16]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4),(1,2),(0,2)],[0]⟩,
    ⟨64,[(3,5),(0,3)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4),(1,2)],[0]⟩,
    ⟨64,[(3,5),(1,3),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨14,[(1,2),(0,2)],[150,151,110,74,162]⟩,
    ⟨33,[(4,5),(3,4),(0,3)],[150,151,110,74,162]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(1,2)],[150,151,148,21,68,162]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨33,[(4,5),(3,4),(1,3),(0,1)],[150,151,148,21,68,162]⟩,
    ⟨14,[],[137,56,19,149]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨33,[(4,5),(3,4),(2,3),(1,2),(0,1)],[137,56,19,149]⟩,
    ⟨24,[],[32,30]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨54,[(4,5),(3,4),(2,3),(1,2),(0,1)],[32,30]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
