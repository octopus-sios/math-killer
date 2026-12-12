import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_22233 : ∀ q, In d5_22233.main q → Spoke (entries catalogue) d5_22233.boundary d5_22233.d q := by
  apply jobs_suffice
  refine advance [⟨19,[(3,4),(2,4),(1,4),(0,4)],[89,93,81,94,74]⟩,
    ⟨40,[(0,5)],[89,93,81,94,74]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(2,4),(0,4)],[9,10]⟩,
    ⟨38,[(3,4),(1,2),(0,5)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(2,4),(1,4),(0,4)],[7,9,10]⟩,
    ⟨38,[(3,4),(0,5)],[4,5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(0,4)],[7,9,10]⟩,
    ⟨38,[(1,2),(0,5)],[4,5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(1,4),(0,4)],[9,10]⟩,
    ⟨38,[(0,5)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨17,[(3,4),(2,4),(1,4),(0,4)],[7]⟩,
    noneNeeded,
    ⟨19,[(3,4),(2,4),(1,4)],[89,93,81,74]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨40,[(1,5),(0,1)],[89,93,81,74]⟩,
    ⟨18,[(2,4),(1,4),(0,1)],[9,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(3,4),(2,5),(1,5),(0,2)],[4,5]⟩,
    ⟨18,[(2,4),(1,4)],[7,9]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(3,4),(1,5),(0,1)],[4,5]⟩,
    ⟨18,[(3,4),(2,4),(1,4),(0,1)],[9,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(2,5),(1,5),(0,2)],[4,5]⟩,
    ⟨18,[(3,4),(2,4),(1,4)],[7,9]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(1,5),(0,1)],[4,5]⟩,
    ⟨17,[(3,4),(2,4),(1,4)],[7]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨19,[(3,4),(2,4)],[93,89,81,95,90]⟩,
    ⟨40,[(2,5),(1,2),(0,1)],[93,89,81,95,90]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(2,4),(0,1)],[7,9]⟩,
    ⟨38,[(3,4),(2,5),(0,2)],[4,5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(2,4)],[9,7]⟩,
    ⟨38,[(3,4),(2,5),(1,2),(0,1)],[4,5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(0,1)],[9,7]⟩,
    ⟨38,[(2,5),(0,2)],[4,5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4)],[7,9]⟩,
    ⟨38,[(2,5),(1,2),(0,1)],[4,5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨17,[(3,4),(2,4)],[7]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,2),(0,2)],[5,121,174,66,6,76,176,118,181,214,145,117,175,155,196,102,80,211,198,141,25,107,223,138,139,79,161,49,85,195,201,165,205,231]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(3,5),(0,3)],[4,92,132,51,5,58,138,164,110,89,133,119,107,161,19,149,64,152,150,60,155,175]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,2)],[120,5,80,174,6,9,66,17,175,81,196,88,223,107,25,79,199,83,230,227]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(3,5),(1,3),(0,1)],[132,91,4,5,8,51,133,13,61,19,149,151,63,174,60,150,171]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4)],[178,9,174,118,189,19,175,156,145,88,80,117,140,196,81,222,197,79,107,211,199,230,226,228,225]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(3,5),(2,3),(1,2),(0,1)],[135,132,8,14,133,120,110,15,89,151,61,168,161,174,60,172,106,167,150,170]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[(3,4)],[33,17,30,34]⟩,
    ⟨61,[(3,5),(2,3),(1,2),(0,1)],[20,23,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(1,2),(0,2)],[120,174,66,6,14,176,77,181,182,214,92,208,145,203,117,175,211,25,141,83,79,90,85,223,205]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(0,3)],[91,132,51,5,138,59,164,70,158,110,154,89,133,107,19,161,63,60,68,64,155]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(1,2)],[5,120,174,66,182,193,9,130,156,208,76,26,203,92,118,145,35,155,211,25,196,88,79,210,223]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(1,3),(0,1)],[4,91,132,51,139,147,8,120,158,58,154,70,27,110,119,161,19,151,150,160,60]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[],[120,9,174,18,189,156,217,118,214,159,145,203,193,77,182,181,208,175,88,164,211,130,79,85]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(2,3),(1,2),(0,1)],[91,132,8,14,143,120,165,164,110,154,121,147,59,139,138,133,158,124,161,151,60,150,64]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[],[33,17,30,34]⟩,
    ⟨61,[(4,5),(3,4),(2,3),(1,2),(0,1)],[20,23,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
