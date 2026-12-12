import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_22224 : ∀ q, In d5_22224.main q → Spoke (entries catalogue) d5_22224.boundary d5_22224.d q := by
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
  refine advance [⟨18,[(3,4),(2,4),(1,4)],[7]⟩,
    ⟨38,[(1,5),(0,1)],[4]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨18,[(3,4),(2,4)],[8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4)],[7]⟩,
    ⟨38,[(3,5),(2,3),(1,2),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨13,[],[670,669,671,672,676,673,677,678,613,692,684,693,683,685,695,687,694,675,617,686]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨31,[(4,5),(3,4),(2,3),(1,2),(0,1)],[417,416,418,420,421,382,430,431,25,425,426]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_23333 : ∀ q, In d5_23333.main q → Spoke (entries catalogue) d5_23333.boundary d5_23333.d q := by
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
    ⟨19,[(3,4),(2,4),(1,4)],[93,81,79]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨40,[(1,5),(0,1)],[93,81,79]⟩,
    ⟨18,[(3,4),(2,3),(1,4)],[8,11,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(3,4),(2,4),(1,5),(0,1)],[4]⟩,
    ⟨18,[(2,4),(1,4)],[8,7,10]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(3,4),(1,5),(0,1)],[4]⟩,
    ⟨18,[(3,4),(2,4),(1,4)],[8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(1,5),(0,1)],[4]⟩,
    ⟨19,[(3,4),(2,4)],[81,89,74,46]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨40,[(2,5),(1,2),(0,1)],[81,89,74,46]⟩,
    ⟨18,[(2,4),(1,3)],[8,11,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(4,5),(3,5),(2,5),(1,4),(0,1)],[4]⟩,
    ⟨18,[(2,4)],[7,10]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(3,4),(2,5),(1,2),(0,1)],[4]⟩,
    ⟨18,[(3,4),(2,4)],[8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(2,5),(1,2),(0,1)],[4]⟩,
    ⟨19,[(3,4)],[93,89]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨40,[(3,5),(2,3),(1,2),(0,1)],[93,89]⟩,
    ⟨18,[(3,4),(2,3),(1,3)],[8,7,10]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(4,5),(3,5),(1,4),(0,1)],[4]⟩,
    ⟨18,[(3,4),(2,3)],[7,10]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(4,5),(3,5),(2,4),(1,2),(0,1)],[4]⟩,
    ⟨18,[(3,4)],[10,7,8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(3,5),(2,3),(1,2),(0,1)],[4]⟩,
    ⟨19,[],[93,89,31,38]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨40,[(4,5),(3,4),(2,3),(1,2),(0,1)],[93,89,31,38]⟩,
    ⟨18,[(2,3),(1,3)],[8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(4,5),(1,4),(0,1)],[4]⟩,
    ⟨18,[(2,3)],[8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(4,5),(2,4),(1,2),(0,1)],[4]⟩,
    ⟨18,[],[10,7,8]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨38,[(4,5),(3,4),(2,3),(1,2),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
