import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_01122 : ∀ q, In d5_01122.main q → Spoke (entries catalogue) d5_01122.boundary d5_01122.d q := by
  apply jobs_suffice
  refine advance [⟨16,[(3,4),(2,4),(1,4),(0,4)],[174,118,181,196,175,223]⟩,
    ⟨37,[(0,5)],[132,138,133]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(2,4),(1,4)],[81,85,80,82,94,7,104,36,129,30,17,39,66]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,4),(1,5),(0,1)],[81,85,80,82,94,7,104,36,129,30,17,39,66]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(2,4),(1,4)],[81,3,85,80,82,7,94,60,30,104,129,54,152,53,153,78]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(1,5),(0,1)],[81,3,85,80,82,7,94,60,30,104,129,54,152,53,153,78]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨23,[(3,4),(2,4),(1,4)],[42,29,44,51]⟩,
    ⟨53,[(1,5),(0,1)],[42,29,44,51]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(3,4),(2,4),(1,4)],[1]⟩,
    ⟨52,[(1,5)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(2,4)],[81,3,85,87,80,89,7,104,129,39,97,71,53,58]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,4),(2,5),(1,2),(0,1)],[81,3,85,87,80,89,7,104,129,39,97,71,53,58]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(2,4)],[81,85,87,80,7,104,148,142,38,39]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(2,5),(1,2),(0,1)],[81,85,87,80,7,104,148,142,38,39]⟩,
    ⟨23,[(3,4),(2,4)],[42,1,44,46]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(2,5),(1,2),(0,1)],[42,1,44,46]⟩,
    ⟨22,[(3,4),(2,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(2,5),(1,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(1,2)],[91,140,137,135,98,94,99,50,76,62,157,124,15,128,130,126,170,89,19,110,158,162]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨33,[(3,5),(1,3),(0,1)],[91,140,137,135,98,94,99,50,76,62,157,124,15,128,130,126,170,89,19,110,158,162]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4)],[140,137,91,94,98,50,168,15,138,107,120,102,170,121,158,132,127,126,103,104]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨33,[(3,5),(2,3),(1,2),(0,1)],[140,137,91,94,98,50,168,15,138,107,120,102,170,121,158,132,127,126,103,104]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(3,4)],[5]⟩,
    ⟨34,[(3,5),(2,3),(1,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨24,[(3,4)],[30,31,19,8,32,27]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨54,[(3,5),(2,3),(1,2),(0,1)],[30,31,19,8,32,27]⟩,
    ⟨25,[(3,4),(1,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(3,5),(1,3)],[1]⟩,
    ⟨25,[(3,4)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(3,5),(2,3),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(1,2)],[140,137,135,99,91,94,98,50,76,150,63,124,126,62,85,157,147,158,174,15,39,130,73,134,149]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨33,[(4,5),(3,4),(1,3),(0,1)],[140,137,135,99,91,94,98,50,76,150,63,124,126,62,85,157,147,158,174,15,39,130,73,134,149]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[],[137,91,140,99,135,98,138,50,142,120,53,121,102,168,130,86,161,32,159,19,149]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨33,[(4,5),(3,4),(2,3),(1,2),(0,1)],[137,91,140,99,135,98,138,50,142,120,53,121,102,168,130,86,161,32,159,19,149]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[],[5]⟩,
    ⟨34,[(4,5),(3,4),(2,3),(1,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨24,[],[30,19,31,8,28,23]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨54,[(4,5),(3,4),(2,3),(1,2),(0,1)],[30,19,31,8,28,23]⟩,
    ⟨25,[(1,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(4,5),(3,4),(1,3)],[1]⟩,
    ⟨25,[],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(4,5),(3,4),(2,3),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
