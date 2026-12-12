import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d4_1234 : ∀ q, In d4_1234.main q → Spoke (entries catalogue) d4_1234.boundary d4_1234.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨10,[(2,3)],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨9,[],[0]⟩,
    ⟨25,[(3,4),(2,3),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(3,4),(2,3),(1,2),(0,1)],[0]⟩,
    ⟨55,[(3,5),(2,4),(1,3),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_2224 : ∀ q, In d4_2224.main q → Spoke (entries catalogue) d4_2224.boundary d4_2224.d q := by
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
    ⟨7,[],[10,11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(3,4),(2,3),(1,2),(0,1)],[5]⟩,
    ⟨15,[(4,5),(3,4),(2,3),(1,2),(0,1)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨34,[(3,5),(2,4),(1,3),(0,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_1124 : ∀ q, In d4_1124.main q → Spoke (entries catalogue) d4_1124.boundary d4_1124.d q := by
  apply jobs_suffice
  refine advance [⟨10,[(2,3)],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨11,[],[1]⟩,
    ⟨29,[(3,4),(2,3),(1,2),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[(4,5),(3,4),(2,3),(1,2),(0,1)],[1]⟩,
    ⟨65,[(3,5),(2,4),(1,3),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_0112 : ∀ q, In d4_0112.main q → Spoke (entries catalogue) d4_0112.boundary d4_0112.d q := by
  apply jobs_suffice
  refine advance [⟨9,[(2,3),(1,3)],[0]⟩,
    ⟨25,[(1,4),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(1,4),(0,1)],[0]⟩,
    ⟨55,[(3,4),(2,3),(1,5),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨9,[(2,3)],[0]⟩,
    ⟨25,[(2,4),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(2,4),(1,2),(0,1)],[0]⟩,
    ⟨55,[(4,5),(3,4),(2,5),(1,3),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨11,[(1,2)],[1]⟩,
    ⟨29,[(3,4),(1,3),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[(4,5),(3,4),(1,3),(0,1)],[1]⟩,
    ⟨65,[(4,5),(3,5),(2,3),(1,4),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨11,[],[1]⟩,
    ⟨29,[(3,4),(2,3),(1,2),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨29,[(4,5),(3,4),(2,3),(1,2),(0,1)],[1]⟩,
    ⟨65,[(3,5),(2,4),(1,3),(0,2)],[3]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_01111 : ∀ q, In d5_01111.main q → Spoke (entries catalogue) d5_01111.boundary d5_01111.d q := by
  apply jobs_suffice
  refine advance [⟨13,[(3,4),(2,4),(1,4),(0,4)],[667,674,303]⟩,
    ⟨31,[(0,5)],[414,419,188]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(1,4)],[135,96,138,150]⟩,
    ⟨33,[(3,4),(2,3),(1,5),(0,1)],[135,96,138,150]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(1,4)],[135,96,138,150]⟩,
    ⟨33,[(2,3),(1,5),(0,1)],[135,96,138,150]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(2,4),(1,4)],[135,96,102,147]⟩,
    ⟨33,[(1,5),(0,1)],[135,96,102,147]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(3,4),(2,4),(1,4)],[5]⟩,
    ⟨34,[(1,5)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(2,4),(1,2)],[135,96,138,150]⟩,
    ⟨33,[(4,5),(3,4),(2,5),(1,3),(0,1)],[135,96,138,150]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(2,4),(1,2)],[135,96,138,150]⟩,
    ⟨33,[(3,5),(2,5),(1,3),(0,1)],[135,96,138,150]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(2,4)],[135,96,102,137]⟩,
    ⟨33,[(2,5),(1,2),(0,1)],[135,96,102,137]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(3,4),(2,4)],[5]⟩,
    ⟨34,[(2,5),(1,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(2,3),(1,2)],[135,96,157,137]⟩,
    ⟨33,[(3,5),(2,4),(1,3),(0,1)],[135,96,157,137]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4),(1,2)],[135,140,96,138]⟩,
    ⟨33,[(3,5),(1,3),(0,1)],[135,140,96,138]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(3,4)],[135,140,96,138]⟩,
    ⟨33,[(3,5),(2,3),(1,2),(0,1)],[135,140,96,138]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(3,4)],[5]⟩,
    ⟨34,[(3,5),(2,3),(1,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(2,3),(1,2)],[135,96,157,147]⟩,
    ⟨33,[(4,5),(3,4),(2,4),(1,3),(0,1)],[135,96,157,147]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[(1,2)],[135,140,96,138]⟩,
    ⟨33,[(4,5),(3,4),(1,3),(0,1)],[135,140,96,138]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[],[135,140,96,138]⟩,
    ⟨33,[(4,5),(3,4),(2,3),(1,2),(0,1)],[135,140,96,138]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[],[5]⟩,
    ⟨34,[(4,5),(3,4),(2,3),(1,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
