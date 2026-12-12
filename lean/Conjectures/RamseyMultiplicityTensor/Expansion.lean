import Conjectures.RamseyMultiplicityTensor.Core

/-! Polarization, grouped by the isomorphism type of the marked edges. -/
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem expandT {a b : G → ℝ} (ha : Sym a) (hb : Sym b) (r s : ℝ) :
    K (fun i => r * a i + s * b i) (fun i => r * a i + s * b i) U (fun i => r * a i + s * b i) U U =
      1 * r ^ 3 * s ^ 0 * K a a U a U U +
      3 * r ^ 2 * s ^ 1 * K b a U a U U +
      3 * r ^ 1 * s ^ 2 * K b b U a U U +
      1 * r ^ 0 * s ^ 3 * K b b U b U U := by
  have habUaUU : K a b U a U U = K b a U a U U := s12 ha
  have hbaUbUU : K b a U b U U = K b b U a U U := s01 hb ha us hb us
  have haaUbUU : K a a U b U U = K a b U a U U := s01 ha ha us hb us
  have habUbUU : K a b U b U U = K b a U b U U := s12 hb
  simp only [lin0, lin1, lin2, lin3, lin4, lin5]
  rw [habUbUU,
      haaUbUU,
      hbaUbUU,
      habUaUU]
  ring

theorem expandC {a b : G → ℝ} (ha : Sym a) (hb : Sym b) (r s : ℝ) :
    K (fun i => r * a i + s * b i) (fun i => r * a i + s * b i) U U (fun i => r * a i + s * b i) (fun i => r * a i + s * b i) =
      1 * r ^ 4 * s ^ 0 * K a a U U a a +
      4 * r ^ 3 * s ^ 1 * K b a U U a a +
      4 * r ^ 2 * s ^ 2 * K b b U U a a +
      2 * r ^ 2 * s ^ 2 * K b a U U a b +
      4 * r ^ 1 * s ^ 3 * K b b U U b a +
      1 * r ^ 0 * s ^ 4 * K b b U U b b := by
  have habUUaa : K a b U U a a = K b a U U a a := s12 us
  have hbUbaUa : K b U b a U a = K b b U U a a := s23 ha
  have habUUba : K a b U U b a = K b a U U a b := s12 us
  have hbbUUab : K b b U U a b = K b b U U b a := s12 us
  have haUbaUa : K a U b a U a = K a b U U a a := s23 ha
  have hUbbaaU : K U b b a a U = K b U b a U a := s12 ha
  have hbaUUba : K b a U U b a = K b U b a U a := s01 hb ha us us hb
  have hbUbaUb : K b U b a U b = K b b U U a b := s23 hb
  have haaUUba : K a a U U b a = K a U b a U a := s01 ha ha us us hb
  have hUaabbU : K U a a b b U = K U b b a a U := s01 us ha ha hb hb
  have habUUab : K a b U U a b = K b a U U b a := s12 us
  have hbaUUbb : K b a U U b b = K b U b a U b := s01 hb ha us us hb
  have haaUUab : K a a U U a b = K a a U U b a := s12 us
  have haUabUb : K a U a b U b = K U a a b b U := s12 hb
  have habUUbb : K a b U U b b = K b a U U b b := s12 us
  have haaUUbb : K a a U U b b = K a U a b U b := s23 hb
  simp only [lin0, lin1, lin2, lin3, lin4, lin5]
  rw [haaUUbb,
      habUUbb,
      haUabUb,
      haaUUab,
      hbaUUbb,
      habUUab,
      hUaabbU,
      haaUUba,
      hbUbaUb,
      hbaUUba,
      hUbbaaU,
      haUbaUa,
      hbbUUab,
      habUUba,
      hbUbaUa,
      habUUaa]
  ring

theorem expand {a b : G → ℝ} (ha : Sym a) (hb : Sym b) (r s : ℝ) :
    K (fun i => r * a i + s * b i) (fun i => r * a i + s * b i) (fun i => r * a i + s * b i) (fun i => r * a i + s * b i) (fun i => r * a i + s * b i) (fun i => r * a i + s * b i) =
      1 * r ^ 6 * s ^ 0 * K a a a a a a +
      6 * r ^ 5 * s ^ 1 * K b a a a a a +
      12 * r ^ 4 * s ^ 2 * K b b a a a a +
      3 * r ^ 4 * s ^ 2 * K b a a a a b +
      4 * r ^ 3 * s ^ 3 * K b b a b a a +
      4 * r ^ 3 * s ^ 3 * K b b b a a a +
      12 * r ^ 3 * s ^ 3 * K b b a a b a +
      12 * r ^ 2 * s ^ 4 * K b b b b a a +
      3 * r ^ 2 * s ^ 4 * K b b a a b b +
      6 * r ^ 1 * s ^ 5 * K b b b b b a +
      1 * r ^ 0 * s ^ 6 * K b b b b b b := by
  have habaaaa : K a b a a a a = K b a a a a a := s12 ha
  have hbabaaa : K b a b a a a = K b b a a a a := s23 ha
  have hbaabaa : K b a a b a a = K b b a a a a := s01 hb ha ha hb ha
  have habaaba : K a b a a b a = K b a a a a b := s12 ha
  have hbababa : K b a b a b a = K b b a b a a := s23 ha
  have hbaabba : K b a a b b a = K b b b a a a := s01 hb ha ha hb hb
  have hbbaaab : K b b a a a b = K b b a a b a := s12 ha
  have hbabbaa : K b a b b a a = K b b a a b a := s23 ha
  have hbbbaba : K b b b a b a = K b b b b a a := s23 ha
  have hbbabba : K b b a b b a = K b b b b a a := s01 hb hb ha hb hb
  have hbabbab : K b a b b a b = K b b a a b b := s23 hb
  have hbbbbab : K b b b b a b = K b b b b b a := s12 hb
  have haabaaa : K a a b a a a = K a b a a a a := s23 ha
  have haaabaa : K a a a b a a = K a b a a a a := s01 ha ha ha hb ha
  have habbaaa : K a b b a a a = K b a b a a a := s12 ha
  have hbaaaba : K b a a a b a = K b a b a a a := s01 hb ha ha ha hb
  have hababaa : K a b a b a a = K b a a b a a := s12 hb
  have haabbaa : K a a b b a a = K a b a a b a := s23 ha
  have habbaab : K a b b a a b = K b a b a b a := s12 ha
  have hababab : K a b a b a b = K b a a b b a := s12 hb
  have hbabaab : K b a b a a b = K b b a a a b := s23 hb
  have hbaabab : K b a a b a b = K b b a a a b := s01 hb ha ha hb ha
  have habbbaa : K a b b b a a = K b a b b a a := s12 hb
  have hbbbaab : K b b b a a b = K b b b a b a := s12 ha
  have hbabbba : K b a b b b a = K b b b a b a := s01 hb ha hb hb hb
  have hbbabab : K b b a b a b = K b b a b b a := s12 hb
  have habbbba : K a b b b b a = K b a b b a b := s12 hb
  have hbbbabb : K b b b a b b = K b b b b a b := s23 hb
  have hbbabbb : K b b a b b b = K b b b b a b := s01 hb hb ha hb hb
  have haaaaba : K a a a a b a = K a a b a a a := s01 ha ha ha ha hb
  have haaabba : K a a a b b a = K a b b a a a := s01 ha ha ha hb hb
  have habaaab : K a b a a a b = K b a a a b a := s12 ha
  have haababa : K a a b a b a = K a b a b a a := s23 ha
  have haaabbb : K a a a b b b = K a b b a a b := s01 ha ha ha hb hb
  have haababb : K a a b a b b = K a b a b a b := s23 hb
  have habbaba : K a b b a b a = K b a b a a b := s12 ha
  have hbaaabb : K b a a a b b = K b a b a a b := s01 hb ha ha ha hb
  have hababba : K a b a b b a = K b a a b a b := s12 hb
  have hbaabbb : K b a a b b b = K b b b a a b := s01 hb ha ha hb hb
  have habbbab : K a b b b a b = K b a b b b a := s12 hb
  have hbababb : K b a b a b b = K b b a b a b := s23 hb
  have hbabbbb : K b a b b b b = K b b b a b b := s01 hb ha hb hb hb
  have haaaaab : K a a a a a b = K a a a a b a := s12 ha
  have haaabab : K a a a b a b = K a a a b b a := s12 hb
  have haabaab : K a a b a a b = K a b a a a b := s23 hb
  have haabbba : K a a b b b a = K a b b a b a := s01 ha ha hb hb hb
  have habaabb : K a b a a b b = K b a a a b b := s12 ha
  have hababbb : K a b a b b b = K b a a b b b := s12 hb
  have habbabb : K a b b a b b = K a b b b a b := s23 hb
  have habbbbb : K a b b b b b = K b a b b b b := s12 hb
  have haaaabb : K a a a a b b = K a a a b a b := s23 hb
  have haabbab : K a a b b a b = K a a b b b a := s12 hb
  have haabbbb : K a a b b b b = K a b a b b b := s23 hb
  simp only [lin0, lin1, lin2, lin3, lin4, lin5]
  rw [haabbbb,
      haabbab,
      haaaabb,
      habbbbb,
      habbabb,
      hababbb,
      habaabb,
      haabbba,
      haabaab,
      haaabab,
      haaaaab,
      hbabbbb,
      hbababb,
      habbbab,
      hbaabbb,
      hababba,
      hbaaabb,
      habbaba,
      haababb,
      haaabbb,
      haababa,
      habaaab,
      haaabba,
      haaaaba,
      hbbabbb,
      hbbbabb,
      habbbba,
      hbbabab,
      hbabbba,
      hbbbaab,
      habbbaa,
      hbaabab,
      hbabaab,
      hababab,
      habbaab,
      haabbaa,
      hababaa,
      hbaaaba,
      habbaaa,
      haaabaa,
      haabaaa,
      hbbbbab,
      hbabbab,
      hbbabba,
      hbbbaba,
      hbabbaa,
      hbbaaab,
      hbaabba,
      hbababa,
      habaaba,
      hbaabaa,
      hbabaaa,
      habaaaa]
  ring

end RamseyTensor
