import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_22444 : ∀ q, In d5_22444.main q → Spoke (entries catalogue) d5_22444.boundary d5_22444.d q := by
  apply jobs_suffice
  refine advance [⟨17,[(3,4),(2,4)],[7]⟩,
    noneNeeded,
    ⟨17,[(3,4)],[7]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨17,[],[7]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_22244 : ∀ q, In d5_22244.main q → Spoke (entries catalogue) d5_22244.boundary d5_22244.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨27,[(3,4)],[35,31,33]⟩,
    ⟨61,[(3,5),(2,3),(1,2),(0,1)],[21]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[],[35,31,33]⟩,
    ⟨61,[(4,5),(3,4),(2,3),(1,2),(0,1)],[21]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_23344 : ∀ q, In d5_23344.main q → Spoke (entries catalogue) d5_23344.boundary d5_23344.d q := by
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
  refine advance [⟨18,[(3,4)],[8,11,7,10]⟩,
    ⟨38,[(3,5),(2,3),(1,2),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[],[8,11,7,10]⟩,
    ⟨38,[(4,5),(3,4),(2,3),(1,2),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_01234 : ∀ q, In d5_01234.main q → Spoke (entries catalogue) d5_01234.boundary d5_01234.d q := by
  apply jobs_suffice
  refine advance [noneNeeded,
    noneNeeded,
    ⟨26,[(3,4),(2,4)],[3,4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(2,5),(1,2),(0,1)],[3,4]⟩,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨28,[(3,4)],[5,3]⟩,
    ⟨64,[(3,5),(2,3),(1,2),(0,1)],[5,3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    noneNeeded,
    noneNeeded,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨25,[],[0]⟩,
    ⟨55,[(4,5),(3,4),(2,3),(1,2)],[1]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_02224 : ∀ q, In d5_02224.main q → Spoke (entries catalogue) d5_02224.boundary d5_02224.d q := by
  apply jobs_suffice
  refine advance [⟨26,[(3,4),(1,4)],[0]⟩,
    ⟨60,[(2,3),(1,5),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(1,4)],[0]⟩,
    ⟨60,[(1,5),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨26,[(3,4),(2,4),(1,2)],[0]⟩,
    ⟨60,[(3,5),(2,5),(1,3),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4)],[0]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨26,[(3,4),(1,2)],[0]⟩,
    ⟨60,[(3,5),(1,3),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4)],[0]⟩,
    ⟨60,[(3,5),(2,3),(1,2),(0,1)],[0]⟩,
    noneNeeded] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [noneNeeded,
    ⟨15,[],[5]⟩,
    ⟨34,[(4,5),(3,4),(2,3),(1,2)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

theorem spoke_d5_11224 : ∀ q, In d5_11224.main q → Spoke (entries catalogue) d5_11224.boundary d5_11224.d q := by
  apply jobs_suffice
  refine advance [⟨18,[(3,4),(2,4),(1,4),(0,4)],[8]⟩,
    ⟨38,[(0,5)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(1,4)],[8,11]⟩,
    ⟨38,[(1,5),(0,1)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[(3,4),(2,4)],[32,16]⟩,
    ⟨61,[(2,5),(1,2),(0,1)],[11]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(0,1)],[0]⟩,
    ⟨60,[(2,5),(0,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4)],[0]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[(3,4)],[33]⟩,
    ⟨61,[(3,5),(2,3),(1,2),(0,1)],[20]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(0,1)],[0]⟩,
    ⟨60,[(3,5),(2,3),(0,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4)],[0]⟩,
    ⟨60,[(3,5),(2,3),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨14,[],[50,135,137,141,152,157,146,15,107,153,147,158,40,155,156,149,161,163,148,162]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨33,[(4,5),(3,4),(2,3),(1,2),(0,1)],[50,135,137,141,152,157,146,15,107,153,147,158,40,155,156,149,161,163,148,162]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
