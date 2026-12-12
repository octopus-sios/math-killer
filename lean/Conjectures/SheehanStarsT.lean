import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_01113 : ∀ q, In d5_01113.main q → Spoke (entries catalogue) d5_01113.boundary d5_01113.d q := by
  apply jobs_suffice
  refine advance [⟨27,[(3,4),(2,4),(1,4),(0,4)],[31]⟩,
    ⟨61,[(0,5)],[21]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(2,4),(1,4)],[84,13,19,94]⟩,
    ⟨51,[(1,5),(0,1)],[84,13,19,94]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4),(1,4)],[0]⟩,
    ⟨64,[(2,3),(1,5),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4),(2,4),(1,4)],[0]⟩,
    ⟨64,[(1,5),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨21,[(3,4),(2,4)],[84,13,19,74]⟩,
    ⟨51,[(2,5),(1,2),(0,1)],[84,13,19,74]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4),(2,4),(1,2)],[0]⟩,
    ⟨64,[(3,5),(2,5),(1,3),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨28,[(3,4),(2,4)],[0]⟩,
    ⟨64,[(2,5),(1,2),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨21,[(3,4)],[84,92,104,137,74,120]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,5),(2,3),(1,2),(0,1)],[84,92,104,137,74,120]⟩,
    ⟨28,[(3,4),(1,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨64,[(3,5),(1,3),(0,1)],[0]⟩,
    ⟨28,[(3,4)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨64,[(3,5),(2,3),(1,2),(0,1)],[0]⟩,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨12,[],[115,116,97,98,118,59,94]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨30,[(4,5),(3,4),(2,3),(1,2),(0,1)],[115,116,97,98,118,59,94]⟩,
    ⟨29,[(2,3),(1,3)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨65,[(4,5),(1,4)],[3]⟩,
    ⟨29,[(2,3)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨65,[(4,5),(2,4),(1,2)],[3]⟩,
    ⟨29,[],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨65,[(4,5),(3,4),(2,3),(1,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_00123 : ∀ q, In d5_00123.main q → Spoke (entries catalogue) d5_00123.boundary d5_00123.d q := by
  apply jobs_suffice
  refine advance [⟨26,[(3,4),(2,4),(1,4),(0,4)],[0]⟩,
    ⟨60,[(0,5)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(1,4)],[0]⟩,
    ⟨60,[(1,5),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨23,[(3,4),(2,4)],[45]⟩,
    ⟨53,[(2,5),(1,2),(0,1)],[45]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨24,[(3,4)],[32]⟩,
    ⟨54,[(3,5),(2,3),(1,2),(0,1)],[32]⟩] ?_ ?_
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
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[(0,1)],[1]⟩,
    ⟨65,[(4,5),(3,4),(2,3),(1,2),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[],[1]⟩,
    ⟨65,[(4,5),(3,4),(2,3),(1,2)],[3]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_33334 : ∀ q, In d5_33334.main q → Spoke (entries catalogue) d5_33334.boundary d5_33334.d q := by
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
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨19,[],[92,95]⟩,
    ⟨40,[(4,5),(3,4),(2,3),(1,2),(0,1)],[92,95]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
