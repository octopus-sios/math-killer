import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_22222 : ∀ q, In d5_22222.main q → Spoke (entries catalogue) d5_22222.boundary d5_22222.d q := by
  apply jobs_suffice
  refine advance [⟨16,[(3,4),(2,3),(1,2),(0,4)],[196,175,187]⟩,
    ⟨37,[(2,4),(1,3),(0,5)],[133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(2,4),(1,2),(0,4)],[118,181]⟩,
    ⟨37,[(3,4),(2,3),(1,3),(0,5)],[132,138]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(1,4),(0,4)],[80,175,71]⟩,
    ⟨37,[(3,4),(2,3),(0,5)],[133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4),(1,2),(0,4)],[138,117,129,49]⟩,
    ⟨37,[(2,3),(1,3),(0,5)],[89]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨16,[(3,4),(2,4),(1,4),(0,4)],[196,175,187,107]⟩,
    ⟨37,[(0,5)],[133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(2,3),(1,4),(0,2)],[80]⟩,
    ⟨37,[(3,5),(2,4),(1,5),(0,3)],[133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(1,4),(0,2)],[79,85]⟩,
    ⟨37,[(4,5),(3,4),(2,5),(1,5),(0,3)],[60,64]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(1,4)],[83]⟩,
    ⟨37,[(3,4),(2,3),(1,5),(0,1)],[63]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,4),(0,2)],[22]⟩,
    ⟨37,[(3,5),(2,5),(1,5),(0,3)],[89]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,4)],[198]⟩,
    noneNeeded,
    ⟨16,[(3,4),(2,4),(1,4)],[199,187]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(1,5),(0,1)],[151]⟩,
    ⟨16,[(3,4),(2,4),(1,3),(0,2)],[145,92]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(2,5),(1,4),(0,3)],[110,70]⟩,
    ⟨16,[(2,4),(1,2),(0,2)],[145,92]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(2,5),(0,3)],[110,70]⟩,
    ⟨16,[(2,4),(1,2)],[187]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4),(1,2),(0,2)],[145,66]⟩,
    ⟨37,[(3,5),(2,5),(0,3)],[110,51]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4),(1,2)],[177,214]⟩,
    ⟨37,[(3,5),(2,5),(1,3),(0,1)],[134,164]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4)],[177,189,214,203]⟩,
    ⟨37,[(2,5),(1,2),(0,1)],[14,134,164,154]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,3),(0,2)],[79,85]⟩,
    ⟨37,[(3,5),(2,4),(1,4),(0,3)],[60,64]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,3),(1,2),(0,2)],[80]⟩,
    ⟨37,[(3,5),(2,4),(0,3)],[133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,3),(1,2)],[199]⟩,
    ⟨37,[(3,5),(2,4),(1,3),(0,1)],[151]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,2),(0,2)],[80]⟩,
    ⟨37,[(3,5),(0,3)],[133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,2)],[199]⟩,
    ⟨37,[(3,5),(1,3),(0,1)],[151]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4)],[198]⟩,
    noneNeeded,
    ⟨16,[(1,3),(0,2)],[203,34]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(2,4),(1,4),(0,3)],[154,26]⟩,
    ⟨16,[(2,3),(1,2),(0,2)],[66,19]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(2,4),(0,3)],[51,15]⟩,
    ⟨16,[(2,3),(1,2)],[177,189,214,198]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(2,4),(1,3),(0,1)],[14,134,164]⟩,
    ⟨16,[(1,2),(0,2)],[145,92]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(4,5),(3,4),(0,3)],[110,70]⟩,
    ⟨16,[(1,2)],[187]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[],[177,156,204]⟩,
    ⟨37,[(4,5),(3,4),(2,3),(1,2),(0,1)],[134,120]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
