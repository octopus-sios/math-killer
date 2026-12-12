import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_11334 : ∀ q, In d5_11334.main q → Spoke (entries catalogue) d5_11334.boundary d5_11334.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(0,1)],[0]⟩,
    ⟨60,[(2,5),(0,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4)],[0]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨26,[(3,4),(0,1)],[0]⟩,
    ⟨60,[(3,5),(2,3),(0,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4)],[0]⟩,
    ⟨60,[(3,5),(2,3),(1,2),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨23,[],[29,42,45,46,49,48,51,52,53]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(4,5),(3,4),(2,3),(1,2),(0,1)],[29,42,45,46,49,48,51,52,53]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_12234 : ∀ q, In d5_12234.main q → Spoke (entries catalogue) d5_12234.boundary d5_12234.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    ⟨18,[(3,4),(2,4),(1,4)],[8,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(1,5),(0,1)],[4]⟩,
    ⟨17,[(3,4),(2,4),(1,4)],[6]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    ⟨18,[(3,4),(2,4)],[8,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(2,5),(1,2),(0,1)],[4]⟩,
    ⟨17,[(3,4),(2,4)],[7]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    ⟨27,[(3,4)],[33,29,31,30]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨61,[(3,5),(2,3),(1,2),(0,1)],[18,21,19]⟩,
    ⟨26,[(3,4),(1,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,5),(1,3),(0,1)],[0]⟩,
    ⟨26,[(3,4)],[2,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,5),(2,3),(1,2),(0,1)],[2,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[],[1,80,81,83,84,85,5,3,87,94,89,104,92,19,99,82,86,110,116,98,100,119,103,114,152,97,20,101,106,96,118,129,107,108,148,113,39,122,123,124,60,142,149,150,91,95,112,120,121,133,137,146,147,153,125,135,138,158]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,4),(2,3),(1,2),(0,1)],[1,80,81,83,84,85,5,3,87,94,89,104,92,19,99,82,86,110,116,98,100,119,103,114,152,97,20,101,106,96,118,129,107,108,148,113,39,122,123,124,60,142,149,150,91,95,112,120,121,133,137,146,147,153,125,135,138,158]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_22334 : ∀ q, In d5_22334.main q → Spoke (entries catalogue) d5_22334.boundary d5_22334.d q := by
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
    ⟨18,[(3,4),(2,4),(0,1)],[8,10]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(2,5),(0,2)],[4]⟩,
    ⟨18,[(3,4),(2,4)],[8,10,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(2,5),(1,2),(0,1)],[4]⟩,
    ⟨17,[(3,4),(2,4)],[7]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(0,1)],[7,8]⟩,
    ⟨38,[(3,5),(2,3),(0,2)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4)],[7,8]⟩,
    ⟨38,[(3,5),(2,3),(1,2),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨17,[(3,4)],[7]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[],[178,174,183,63,182,181,193,145,192,214,180,217,175,208,198,184,118,186,185,199,203,140,196,216,92,210,211,204,218,187,195,201,222,223,224,228,80,141,205,165,226,227,231,155,225,229]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(2,3),(1,2),(0,1)],[135,132,140,48,139,138,147,146,110,137,164,165,133,158,141,150,142,63,151,154,161,149,106,70,160,174,107,166,152,168,169,172,148,61,155,167,171,175,119,170]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
