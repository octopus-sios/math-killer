import Conjectures.Sheehan.Star
import Conjectures.Sheehan.Chunk

namespace Sheehan.Sheet
open Cube
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem spoke_d5_12223 : ∀ q, In d5_12223.main q → Spoke (entries catalogue) d5_12223.boundary d5_12223.d q := by
  apply jobs_suffice
  refine advance [⟨19,[(3,4),(2,4),(1,4),(0,4)],[81]⟩,
    ⟨40,[(0,5)],[81]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(0,4)],[7]⟩,
    ⟨38,[(2,3),(1,2),(0,5)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(0,4)],[7]⟩,
    ⟨38,[(1,2),(0,5)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨18,[(3,4),(2,4),(1,4),(0,4)],[7]⟩,
    ⟨38,[(0,5)],[4]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,4)],[120,118,174,67,121,122,117,138,88,22,13,196,23,79]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(2,3),(1,5),(0,1)],[91,132,52,92,93,89,105,149]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4),(1,4)],[5,176,174,122,38,80,133,208,181,92,117,196,219,223,218,107,195,141,79]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(1,5),(0,1)],[132,4,93,30,101,138,158,89,70,61,107,19,166,149,148]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[(3,4),(2,4),(1,4)],[35,15,9,37,18]⟩,
    ⟨50,[(1,5),(0,1)],[35,15,9,37,18]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[(3,4),(2,4),(1,4)],[33,31]⟩,
    ⟨61,[(1,5),(0,1)],[22,21]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(1,4)],[2]⟩,
    ⟨60,[(2,3),(1,5),(0,1)],[2]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(1,4)],[0,3]⟩,
    ⟨60,[(1,5),(0,1)],[0,3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4),(1,2)],[120,174,67,9,122,118,159,214,203,145,175,182,128,210,198,230]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(3,5),(2,5),(1,3),(0,1)],[91,132,52,8,93,14,164,110,133,98,156,174,150]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(2,4)],[178,5,9,122,38,154,19,135,18,214,66,182,174,208,150,145,92,203,160,128,102,175,198]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(2,5),(1,2),(0,1)],[4,135,8,15,93,103,14,30,118,132,164,110,158,154,70,98,117,78,133,150]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨20,[(3,4),(2,4)],[35,15]⟩,
    ⟨50,[(2,5),(1,2),(0,1)],[35,15]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨27,[(3,4),(2,4)],[33,31]⟩,
    ⟨61,[(2,5),(1,2),(0,1)],[22,21]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4),(1,2)],[2]⟩,
    ⟨60,[(3,5),(2,5),(1,3),(0,1)],[2]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨26,[(3,4),(2,4)],[0,3]⟩,
    ⟨60,[(2,5),(1,2),(0,1)],[0,3]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4),(1,2)],[176,174,122,133,119,80,181,208,175,92,145,195,141,210,165,83,221]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(3,5),(1,3),(0,1)],[132,93,138,133,101,90,158,110,61,107,63,148,156,167]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨16,[(3,4)],[174,176,178,121,122,181,138,175,117,208,80,145,140,23,230]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨37,[(3,5),(2,3),(1,2),(0,1)],[132,135,92,138,93,133,89,158,110,105,174]⟩,
    ⟨20,[(3,4)],[35,15,16,30,18]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨50,[(3,5),(2,3),(1,2),(0,1)],[35,15,16,30,18]⟩,
    ⟨27,[(3,4)],[32,31]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨61,[(3,5),(2,3),(1,2),(0,1)],[21]⟩,
    ⟨26,[(3,4),(1,2)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,5),(1,3),(0,1)],[0]⟩,
    ⟨26,[(3,4)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨60,[(3,5),(2,3),(1,2),(0,1)],[0]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨13,[],[639,118,321,667,386,299,415,676,647,674,642,671,618,126,329,128,167,80,155,387,503,51,617,675,501,695,138,472,133,684,680,595,646,449,623,217,682,369,482,541,487,666,692,445,658,404,491]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨31,[(4,5),(3,4),(2,3),(1,2),(0,1)],[397,74,200,414,240,186,258,420,402,79,419,400,418,384,97,205,103,49,31,85,251,422,302,412,430,279,408,424,425,191,305,135,370,387]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(2,3),(1,3)],[3,85,81,87,80,89,84,94,99,7,36,37,20,17,97,18,60,91,112,71,95,96,107,33,120]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(1,4),(0,1)],[3,85,81,87,80,89,84,94,99,7,36,37,20,17,97,18,60,91,112,71,95,96,107,33,120]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[(2,3)],[3,85,81,83,89,80,6,87,7,86,97,94,116,91,117,98,96,140,16,151,95]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(2,4),(1,2),(0,1)],[3,85,81,83,89,80,6,87,7,86,97,94,116,91,117,98,96,140,16,151,95]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨21,[],[84,80,89,5,93,104,94,19,7,82,85,87,116,97,98,100,16,119,33,95,122,111,74]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  refine advance [⟨51,[(4,5),(3,4),(2,3),(1,2),(0,1)],[84,80,89,5,93,104,94,19,7,82,85,87,116,97,98,100,16,119,33,95,122,111,74]⟩] ?_ ?_
  · as_aux_lemma => decide +kernel
  exact finished (by decide +kernel)

end Sheehan.Sheet
