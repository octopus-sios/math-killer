import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_02222 : ∀ q, In d5_02222.main q → Spoke (entries catalogue) d5_02222.boundary d5_02222.d q := by
  apply jobs_suffice
  refine advance [⟨19,[(3,4),(2,4),(1,4),(0,4)],[89]⟩,
    ⟨40,[(0,5)],[89]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(2,3),(1,4)],[80,1,85,5,82,87,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,4),(2,4),(1,5),(0,1)],[80,1,85,5,82,87,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(2,4),(1,4)],[80,88,82,89,83,19,17]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,4),(1,5),(0,1)],[80,88,82,89,83,19,17]⟩,
    ⟨22,[(1,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(3,4),(2,3),(1,5)],[3]⟩,
    ⟨21,[(3,4),(2,4),(1,4)],[81,80,83,82,3,87,7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(1,5),(0,1)],[81,80,83,82,3,87,7]⟩,
    ⟨22,[(3,4),(1,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(2,3),(1,5)],[3]⟩,
    ⟨22,[(3,4),(2,4),(1,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(1,5)],[3]⟩,
    ⟨21,[(2,4),(1,3)],[80,81,5,85,82,87,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,5),(2,5),(1,4),(0,1)],[80,81,5,85,82,87,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(2,4)],[80,1,83,85,82,19,100]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,4),(2,5),(1,2),(0,1)],[80,1,83,85,82,19,100]⟩,
    ⟨22,[(2,4),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(4,5),(3,4),(2,5),(1,3)],[3]⟩,
    ⟨21,[(3,4),(2,4)],[80,81,89,82,98,91,27]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(2,5),(1,2),(0,1)],[80,81,89,82,98,91,27]⟩,
    ⟨22,[(3,4),(2,4),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(3,5),(2,5),(1,3)],[3]⟩,
    ⟨22,[(3,4),(2,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(2,5),(1,2)],[3]⟩,
    ⟨21,[(3,4),(2,3),(1,3)],[80,88,82,89,3,94,97]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,5),(1,4),(0,1)],[80,88,82,89,3,94,97]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(2,3)],[80,1,5,82,3,94,48,97]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,5),(2,4),(1,2),(0,1)],[80,1,5,82,3,94,48,97]⟩,
    ⟨22,[(3,4),(2,3),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(3,5),(2,4),(1,3)],[3]⟩,
    ⟨21,[(3,4)],[1,80,5,82,3,94,97,36,39]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,5),(2,3),(1,2),(0,1)],[1,80,5,82,3,94,97,36,39]⟩,
    ⟨22,[(3,4),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(3,5),(1,3)],[3]⟩,
    ⟨22,[(3,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(3,5),(2,3),(1,2)],[3]⟩,
    ⟨21,[(2,3),(1,3)],[1,80,85,82,83,7,87]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(1,4),(0,1)],[1,80,85,82,83,7,87]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(2,3)],[80,81,89,82,98,91,108]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(2,4),(1,2),(0,1)],[80,81,89,82,98,91,108]⟩,
    ⟨22,[(2,3),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(4,5),(3,4),(2,4),(1,3)],[3]⟩,
    ⟨21,[],[1,80,83,85,82,19,17,77,97,99]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,4),(2,3),(1,2),(0,1)],[1,80,83,85,82,19,17,77,97,99]⟩,
    ⟨22,[(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(4,5),(3,4),(1,3)],[3]⟩,
    ⟨22,[],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(4,5),(3,4),(2,3),(1,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
