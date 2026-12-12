import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_11222 : ∀ q, In d5_11222.main q → Spoke (entries catalogue) d5_11222.boundary d5_11222.d q := by
  apply jobs_suffice
  refine advance [⟨16,[(1,4),(0,4)],[174,118,175,196]⟩,
    ⟨37,[(3,4),(2,3),(0,5)],[132,133,149]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,4),(0,4)],[174,117,175,118,140]⟩,
    ⟨37,[(2,3),(0,5)],[132,89,133,106]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4),(1,4),(0,4)],[174,176,175,80]⟩,
    ⟨37,[(0,5)],[132,133,61]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[(3,4),(2,4),(1,4),(0,4)],[35]⟩,
    ⟨50,[(0,5)],[35]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(1,4)],[174,181,175,118,196,22]⟩,
    ⟨37,[(3,4),(2,3),(1,5),(0,1)],[132,138,133,149]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,4)],[174,181,140,175]⟩,
    ⟨37,[(2,3),(1,5),(0,1)],[132,138,133,106]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4),(1,4)],[174,80]⟩,
    ⟨37,[(1,5),(0,1)],[132,133,61]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[(3,4),(2,4),(1,4)],[35]⟩,
    ⟨50,[(1,5),(0,1)],[35]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨13,[(3,4),(2,4)],[291,669,667,241,169,254,671]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨31,[(2,5),(1,2),(0,1)],[181,416,414,150,105,157,418]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(2,4),(0,1)],[1,19,87,100,126,95]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,4),(2,5),(0,2)],[1,19,87,100,126,95]⟩,
    ⟨21,[(2,4)],[1,7,82,19,100]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,4),(2,5),(1,2),(0,1)],[1,7,82,19,100]⟩,
    ⟨21,[(3,4),(2,4),(0,1)],[1,85,116]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(2,5),(0,2)],[1,85,116]⟩,
    ⟨21,[(3,4),(2,4)],[1,80,85,7,82]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(2,5),(1,2),(0,1)],[1,80,85,7,82]⟩,
    ⟨23,[(3,4),(2,4)],[42,43,46]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(2,5),(1,2),(0,1)],[42,43,46]⟩,
    ⟨13,[(3,4)],[291,669,667,303,603,671,217,392,257,501]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨31,[(3,5),(2,3),(1,2),(0,1)],[181,416,414,188,374,418,160,135,244]⟩,
    ⟨21,[(3,4),(2,3),(0,1)],[1,94,134]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,5),(2,4),(0,2)],[1,94,134]⟩,
    ⟨21,[(3,4),(2,3)],[1,82,94,32]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,5),(2,4),(1,2),(0,1)],[1,82,94,32]⟩,
    ⟨21,[(3,4),(0,1)],[1,94,134,96,16]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,5),(2,3),(0,2)],[1,94,134,96,16]⟩,
    ⟨21,[(3,4)],[1,7,83,94,96,32]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,5),(2,3),(1,2),(0,1)],[1,7,83,94,96,32]⟩,
    ⟨23,[(3,4)],[42,43]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(3,5),(2,3),(1,2),(0,1)],[42,43]⟩,
    ⟨13,[],[291,669,299,667,312,53,613,671,257,472]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨31,[(4,5),(3,4),(2,3),(1,2),(0,1)],[181,416,186,414,193,33,382,418,160]⟩,
    ⟨21,[(2,3),(0,1)],[1,85,7,116,17]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(2,4),(0,2)],[1,85,7,116,17]⟩,
    ⟨21,[(2,3)],[1,80,85,82,87,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(2,4),(1,2),(0,1)],[1,80,85,82,87,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(0,1)],[1,3,19,87,17,100,96]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,4),(2,3),(0,2)],[1,3,19,87,17,100,96]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[],[1,7,19,17,100,29,16]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,4),(2,3),(1,2),(0,1)],[1,7,19,17,100,29,16]⟩,
    ⟨23,[],[42,43,46]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(4,5),(3,4),(2,3),(1,2),(0,1)],[42,43,46]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
