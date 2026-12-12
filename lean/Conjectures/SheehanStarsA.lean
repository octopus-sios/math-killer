import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d0_ : ∀ q, In d0_.main q → Spoke (entries catalogue) d0_.boundary d0_.d q := by
  apply jobs_suffice
  exact finished (by decide +kernel)

theorem spoke_d1_0 : ∀ q, In d1_0.main q → Spoke (entries catalogue) d1_0.boundary d1_0.d q := by
  apply jobs_suffice
  exact finished (by decide +kernel)

theorem spoke_d2_00 : ∀ q, In d2_00.main q → Spoke (entries catalogue) d2_00.boundary d2_00.d q := by
  apply jobs_suffice
  exact finished (by decide +kernel)

theorem spoke_d3_000 : ∀ q, In d3_000.main q → Spoke (entries catalogue) d3_000.boundary d3_000.d q := by
  apply jobs_suffice
  exact finished (by decide +kernel)

theorem spoke_d4_0000 : ∀ q, In d4_0000.main q → Spoke (entries catalogue) d4_0000.boundary d4_0000.d q := by
  apply jobs_suffice
  exact finished (by decide +kernel)

theorem spoke_d5_00000 : ∀ q, In d5_00000.main q → Spoke (entries catalogue) d5_00000.boundary d5_00000.d q := by
  apply jobs_suffice
  refine advance [⟨12,[(3,4),(2,4),(1,4),(0,4)],[115]⟩,
    ⟨30,[(0,5)],[115]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨12,[(3,4),(2,4),(1,4)],[115]⟩,
    ⟨30,[(1,5),(0,1)],[115]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨12,[(3,4),(2,4)],[115]⟩,
    ⟨30,[(2,5),(1,2),(0,1)],[115]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨12,[(3,4)],[115]⟩,
    ⟨30,[(3,5),(2,3),(1,2),(0,1)],[115]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨12,[],[115]⟩,
    ⟨30,[(4,5),(3,4),(2,3),(1,2),(0,1)],[115]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d2_22 : ∀ q, In d2_22.main q → Spoke (entries catalogue) d2_22.boundary d2_22.d q := by
  apply jobs_suffice
  exact finished (by decide +kernel)

theorem spoke_d3_222 : ∀ q, In d3_222.main q → Spoke (entries catalogue) d3_222.boundary d3_222.d q := by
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
  exact finished (by decide +kernel)

theorem spoke_d3_233 : ∀ q, In d3_233.main q → Spoke (entries catalogue) d3_233.boundary d3_233.d q := by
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
  exact finished (by decide +kernel)

theorem spoke_d3_123 : ∀ q, In d3_123.main q → Spoke (entries catalogue) d3_123.boundary d3_123.d q := by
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
    ⟨6,[],[1]⟩] ?_ ?_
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
  exact finished (by decide +kernel)

theorem spoke_d3_224 : ∀ q, In d3_224.main q → Spoke (entries catalogue) d3_224.boundary d3_224.d q := by
  apply jobs_suffice
  refine advance [⟨6,[],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d3_112 : ∀ q, In d3_112.main q → Spoke (entries catalogue) d3_112.boundary d3_112.d q := by
  apply jobs_suffice
  refine advance [⟨6,[],[1]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_1111 : ∀ q, In d4_1111.main q → Spoke (entries catalogue) d4_1111.boundary d4_1111.d q := by
  apply jobs_suffice
  refine advance [⟨7,[(2,3),(1,3),(0,3)],[10]⟩,
    ⟨15,[(0,4)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(4,5),(0,4)],[5]⟩,
    ⟨34,[(4,5),(3,4),(2,3),(1,2),(0,5)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨7,[(2,3),(1,3)],[10]⟩,
    ⟨15,[(1,4),(0,1)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(4,5),(1,4),(0,1)],[5]⟩,
    ⟨34,[(3,4),(2,3),(1,5),(0,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨7,[(2,3)],[10]⟩,
    ⟨15,[(2,4),(1,2),(0,1)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(4,5),(2,4),(1,2),(0,1)],[5]⟩,
    ⟨34,[(4,5),(3,4),(2,5),(1,3),(0,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨7,[],[10]⟩,
    ⟨15,[(3,4),(2,3),(1,2),(0,1)],[5]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨15,[(4,5),(3,4),(2,3),(1,2),(0,1)],[5]⟩,
    ⟨34,[(3,5),(2,4),(1,3),(0,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d4_2222 : ∀ q, In d4_2222.main q → Spoke (entries catalogue) d4_2222.boundary d4_2222.d q := by
  apply jobs_suffice
  refine advance [⟨8,[(0,3)],[3]⟩,
    ⟨22,[(2,3),(1,2),(0,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(2,3),(1,2),(0,4)],[1]⟩,
    ⟨52,[(4,5),(3,4),(2,4),(1,3),(0,5)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3),(0,3)],[3]⟩,
    ⟨22,[(1,2),(0,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(1,2),(0,4)],[1]⟩,
    ⟨52,[(4,5),(3,4),(1,3),(0,5)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3),(1,3),(0,3)],[3]⟩,
    ⟨22,[(0,4)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(0,4)],[1]⟩,
    ⟨52,[(4,5),(3,4),(2,3),(1,2),(0,5)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(1,3),(0,1)],[3]⟩,
    ⟨22,[(3,4),(2,3),(1,4),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(3,4),(2,3),(1,4),(0,2)],[1]⟩,
    ⟨52,[(3,4),(2,4),(1,5),(0,3)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3),(1,3),(0,1)],[3]⟩,
    ⟨22,[(2,4),(1,4),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(2,4),(1,4),(0,2)],[1]⟩,
    ⟨52,[(3,4),(1,5),(0,3)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3),(1,3)],[3]⟩,
    ⟨22,[(1,4),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(1,4),(0,1)],[1]⟩,
    ⟨52,[(3,4),(2,3),(1,5),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3),(1,2),(0,1)],[3]⟩,
    ⟨22,[(2,4),(1,3),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(2,4),(1,3),(0,2)],[1]⟩,
    ⟨52,[(4,5),(3,5),(2,5),(1,4),(0,3)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3),(0,1)],[3]⟩,
    ⟨22,[(2,4),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(2,4),(0,2)],[1]⟩,
    ⟨52,[(3,4),(2,5),(1,2),(0,3)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(2,3)],[3]⟩,
    ⟨22,[(2,4),(1,2),(0,1)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(2,4),(1,2),(0,1)],[1]⟩,
    ⟨52,[(4,5),(3,4),(2,5),(1,3),(0,2)],[3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨8,[(1,2),(0,1)],[3]⟩,
    ⟨22,[(3,4),(2,3),(1,3),(0,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨22,[(4,5),(3,4),(2,3),(1,3),(0,2)],[1]⟩,
    ⟨52,[(4,5),(3,5),(1,4),(0,3)],[3]⟩] ?_ ?_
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
  exact finished (by decide +kernel)

end Sheehan.Sheet
