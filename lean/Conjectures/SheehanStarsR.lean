import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_01223 : ∀ q, In d5_01223.main q → Spoke (entries catalogue) d5_01223.boundary d5_01223.d q := by
  apply jobs_suffice
  refine advance [⟨18,[(3,4),(2,4),(1,4),(0,4)],[9,11,10]⟩,
    ⟨38,[(0,5)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[(3,4),(2,4),(1,4)],[35,15,26,18]⟩,
    ⟨50,[(1,5),(0,1)],[35,15,26,18]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(1,4)],[2]⟩,
    ⟨60,[(2,3),(1,5),(0,1)],[2]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(1,4)],[0]⟩,
    ⟨60,[(1,5),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4),(2,4)],[81,85,87,80,86,90,19,101,94,82,7,29,129,132,17,100,104,39,106,96,23,30,56,145,59,103,113,119,121,122,45,144,95,123,58]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(2,5),(1,2),(0,1)],[81,85,87,80,86,90,19,101,94,82,7,29,129,132,17,100,104,39,106,96,23,30,56,145,59,103,113,119,121,122,45,144,95,123,58]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨23,[(3,4),(2,4)],[44,42,47,50,45,51,34,40]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(2,5),(1,2),(0,1)],[44,42,47,50,45,51,34,40]⟩,
    ⟨22,[(3,4),(2,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(2,5),(1,2)],[3]⟩,
    ⟨28,[(3,4),(2,4)],[5,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨64,[(2,5),(1,2),(0,1)],[5,4]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(3,4)],[81,87,85,80,3,84,102,105,104,94,100,129,29,6,17,38,132,127,152,143,23,56,141,96,47,155,16,34,144,58]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(3,5),(2,3),(1,2),(0,1)],[81,87,85,80,3,84,102,105,104,94,100,129,29,6,17,38,132,127,152,143,23,56,141,96,47,155,16,34,144,58]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨23,[(3,4)],[44,42,43,49,52,10,55,13]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨53,[(3,5),(2,3),(1,2),(0,1)],[44,42,43,49,52,10,55,13]⟩,
    ⟨22,[(3,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨52,[(3,5),(2,3),(1,2)],[3]⟩,
    ⟨28,[(3,4)],[3,5,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨64,[(3,5),(2,3),(1,2),(0,1)],[3,5,4]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[],[135,137,140,138,50,136,91,139,147,144,150,62,112,141,142,143,15,169,17,155,157,55,56,18,75,31,167,83,41,171,23,76,35,69,168,102,156,21,175,177,59,104,28,30,148,103,68,82,178,43,27,74,121]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨33,[(4,5),(3,4),(2,3),(1,2),(0,1)],[135,137,140,138,50,136,91,139,147,144,150,62,112,141,142,143,15,169,17,155,157,55,56,18,75,31,167,83,41,171,23,76,35,69,168,102,156,21,175,177,59,104,28,30,148,103,68,82,178,43,27,74,121]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[],[5]⟩,
    ⟨34,[(4,5),(3,4),(2,3),(1,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(2,3)],[0]⟩,
    ⟨55,[(4,5),(2,4),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[],[0]⟩,
    ⟨55,[(4,5),(3,4),(2,3),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
