import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_12333 : ∀ q, In d5_12333.main q → Spoke (entries catalogue) d5_12333.boundary d5_12333.d q := by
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
    ⟨18,[(3,4),(2,3),(1,4)],[7,8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(3,4),(2,4),(1,5),(0,1)],[4]⟩,
    ⟨18,[(2,4),(1,4)],[8,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(3,4),(1,5),(0,1)],[4]⟩,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(1,4)],[7,8]⟩,
    ⟨38,[(1,5),(0,1)],[4]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4)],[178,174,121,5,19,66,9,6,154,77,135,192,92,217,84,145,175,203,41,208,222,102,211,88,140,155,166,141,196,210,25,170,221,227,231,213,225]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(2,5),(1,2),(0,1)],[135,132,15,51,92,4,8,5,59,103,14,70,165,110,133,154,168,107,161,78,19,119,125,128,156,175,167,171,163,170]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[(3,4),(2,4)],[35,36,31,9,23,16,32]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(2,5),(1,2),(0,1)],[35,36,31,9,23,16,32]⟩,
    ⟨26,[(2,4)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,4),(2,5),(1,2),(0,1)],[0]⟩,
    ⟨26,[(3,4),(2,4)],[0,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(2,5),(1,2),(0,1)],[0,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4)],[174,176,178,117,181,175,138,196,198,139,79,219,195,107,165,141,85,230]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(3,5),(2,3),(1,2),(0,1)],[132,89,135,138,133,105,107,149,19,60,150,174,64]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[(3,4)],[35,23,33,9,30]⟩,
    ⟨50,[(3,5),(2,3),(1,2),(0,1)],[35,23,33,9,30]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,3)],[0]⟩,
    ⟨60,[(4,5),(3,5),(2,4),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4)],[0]⟩,
    ⟨60,[(3,5),(2,3),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[],[178,120,174,121,122,182,118,125,135,200,208,175,193,126,76,156,192,117,203,160,218,204,196,25,141,83]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(2,3),(1,2),(0,1)],[135,91,132,103,139,93,96,147,133,158,58,120,89,97,146,154,19,63,107,122,166,150]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[],[35,15,24,2,30,18]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(4,5),(3,4),(2,3),(1,2),(0,1)],[35,15,24,2,30,18]⟩,
    ⟨26,[(2,3)],[0,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(4,5),(2,4),(1,2),(0,1)],[0,4]⟩,
    ⟨26,[],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(4,5),(3,4),(2,3),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
