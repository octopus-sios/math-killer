import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d4_1122 : ∀ q, In d4_1122.main q → Spoke (entries catalogue) d4_1122.boundary d4_1122.d q := by
  apply jobs_suffice
  refine advance [⟨8,[(2,3),(1,3),(0,3)],[3,4]⟩,
    ⟨22,[(0,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(0,4)],[1]⟩,
    ⟨52,[(4,5),(3,4),(2,3),(1,2),(0,5)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3),(1,3)],[3,5]⟩,
    ⟨22,[(1,4),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(1,4),(0,1)],[1]⟩,
    ⟨52,[(3,4),(2,3),(1,5),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨7,[(2,3)],[11,10]⟩,
    ⟨15,[(2,4),(1,2),(0,1)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(4,5),(2,4),(1,2),(0,1)],[5]⟩,
    ⟨34,[(4,5),(3,4),(2,5),(1,3),(0,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨9,[(2,3),(0,1)],[0]⟩,
    ⟨25,[(2,4),(0,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(2,4),(0,2)],[0]⟩,
    ⟨55,[(3,4),(2,5),(1,2),(0,3)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨9,[(2,3)],[0]⟩,
    ⟨25,[(2,4),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(2,4),(1,2),(0,1)],[0]⟩,
    ⟨55,[(4,5),(3,4),(2,5),(1,3),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨7,[],[11,10]⟩,
    ⟨15,[(3,4),(2,3),(1,2),(0,1)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(4,5),(3,4),(2,3),(1,2),(0,1)],[5]⟩,
    ⟨34,[(3,5),(2,4),(1,3),(0,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨9,[(0,1)],[0]⟩,
    ⟨25,[(3,4),(2,3),(0,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(3,4),(2,3),(0,2)],[0]⟩,
    ⟨55,[(4,5),(3,5),(2,4),(1,2),(0,3)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨9,[],[0]⟩,
    ⟨25,[(3,4),(2,3),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(3,4),(2,3),(1,2),(0,1)],[0]⟩,
    ⟨55,[(3,5),(2,4),(1,3),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_0222 : ∀ q, In d4_0222.main q → Spoke (entries catalogue) d4_0222.boundary d4_0222.d q := by
  apply jobs_suffice
  refine advance [⟨9,[(1,3)],[0]⟩,
    ⟨25,[(2,3),(1,4),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(2,3),(1,4),(0,1)],[0]⟩,
    ⟨55,[(2,4),(1,5),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨9,[(2,3),(1,3)],[0]⟩,
    ⟨25,[(1,4),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(1,4),(0,1)],[0]⟩,
    ⟨55,[(3,4),(2,3),(1,5),(0,2)],[1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    ⟨9,[(2,3),(1,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(3,4),(2,4),(1,3),(0,1)],[0]⟩,
    ⟨25,[(4,5),(3,4),(2,4),(1,3),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(4,5),(2,5),(1,4),(0,2)],[1]⟩,
    ⟨9,[(2,3)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(2,4),(1,2),(0,1)],[0]⟩,
    ⟨25,[(4,5),(2,4),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨55,[(4,5),(3,4),(2,5),(1,3),(0,2)],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨9,[(1,2)],[0]⟩,
    ⟨25,[(3,4),(1,3),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(3,4),(1,3),(0,1)],[0]⟩,
    ⟨55,[(4,5),(3,5),(2,3),(1,4),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨9,[],[0]⟩,
    ⟨25,[(3,4),(2,3),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[(4,5),(3,4),(2,3),(1,2),(0,1)],[0]⟩,
    ⟨55,[(3,5),(2,4),(1,3),(0,2)],[1]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_2233 : ∀ q, In d4_2233.main q → Spoke (entries catalogue) d4_2233.boundary d4_2233.d q := by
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
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3),(0,1)],[3,4]⟩,
    ⟨22,[(2,4),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(2,4),(0,2)],[1]⟩,
    ⟨52,[(3,4),(2,5),(1,2),(0,3)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3)],[3,4]⟩,
    ⟨22,[(2,4),(1,2),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(2,4),(1,2),(0,1)],[1]⟩,
    ⟨52,[(4,5),(3,4),(2,5),(1,3),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨10,[(2,3)],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(0,1)],[3]⟩,
    ⟨22,[(3,4),(2,3),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(3,4),(2,3),(0,2)],[1]⟩,
    ⟨52,[(4,5),(3,5),(2,4),(1,2),(0,3)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[],[3]⟩,
    ⟨22,[(3,4),(2,3),(1,2),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(3,4),(2,3),(1,2),(0,1)],[1]⟩,
    ⟨52,[(3,5),(2,4),(1,3),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨10,[],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_2244 : ∀ q, In d4_2244.main q → Spoke (entries catalogue) d4_2244.boundary d4_2244.d q := by
  apply jobs_suffice
  refine advance [⟨10,[(2,3)],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨10,[],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_2334 : ∀ q, In d4_2334.main q → Spoke (entries catalogue) d4_2334.boundary d4_2334.d q := by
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
  refine advance [⟨8,[],[3,5,4]⟩,
    ⟨22,[(3,4),(2,3),(1,2),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(3,4),(2,3),(1,2),(0,1)],[1]⟩,
    ⟨52,[(3,5),(2,4),(1,3),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_3333 : ∀ q, In d4_3333.main q → Spoke (entries catalogue) d4_3333.boundary d4_3333.d q := by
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
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
