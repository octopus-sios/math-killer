import Conjectures.ManickamMiklosSinghi.TripleLocation

/-! A binary subdivision with an explicit split coordinate and
threshold. All child boxes are calculated by the kernel. -/
namespace ManickamMiklosSinghi.Triple

inductive Cover
  | leaf (a : Test)
  | d (m : ℤ) (x y : Cover)
  | b (m : ℤ) (x y : Cover)
  | c (m : ℤ) (x y : Cover)
  | r (m : ℤ) (x y : Cover)

namespace Cover

def valid (B : Box) : Cover → Bool
  | leaf a => B.test a
  | d m x y => valid ({B with h := m} : Box).trim x &&
      valid ({B with l := max B.l m} : Box).trim y
  | b m x y => valid ({B with w := m} : Box).trim x &&
      valid ({B with v := m} : Box).trim y
  | c m x y => valid ({B with f := m} : Box).trim x &&
      valid ({B with e := m} : Box).trim y
  | r m x y => valid ({B with R := m} : Box).trim x &&
      valid ({B with r := m} : Box).trim y

theorem sound {B : Box} {d' b' c' r' : ℝ} (o : Inside B d' b' c' r')
    {T : Cover} (h : valid B T) :
    ∃ B' : Box, Inside B' d' b' c' r' ∧ ∃ a : Test, B'.test a := by
  induction T generalizing B with
  | leaf a => exact ⟨B,o,a,h⟩
  | d m x y ix iy =>
    rw [valid] at h
    simp only [Bool.and_eq_true] at h
    rcases le_total (192*d') m with e|e
    · exact ix (Inside.trim (B:={B with h := m}) ⟨o.dl,e,o.bl,o.bh,o.cl,o.ch,o.rl,o.rh,o.cb,o.bd,o.dl0⟩) h.1
    have e' : ((max B.l m:ℤ):ℝ) ≤ 192*d' := by
      rw [Int.cast_max]; exact max_le o.dl e
    exact iy (Inside.trim (B:={B with l := max B.l m})
      ⟨e',o.dh,o.bl,o.bh,o.cl,o.ch,o.rl,o.rh,o.cb,o.bd,o.dl0.trans (le_max_left _ _)⟩) h.2
  | b m x y ix iy =>
    rw [valid] at h
    simp only [Bool.and_eq_true] at h
    rcases le_total (192*b') m with e|e
    · exact ix (Inside.trim (B:={B with w := m}) ⟨o.dl,o.dh,o.bl,e,o.cl,o.ch,o.rl,o.rh,o.cb,o.bd,o.dl0⟩) h.1
    exact iy (Inside.trim (B:={B with v := m}) ⟨o.dl,o.dh,e,o.bh,o.cl,o.ch,o.rl,o.rh,o.cb,o.bd,o.dl0⟩) h.2
  | c m x y ix iy =>
    rw [valid] at h
    simp only [Bool.and_eq_true] at h
    rcases le_total (192*c') m with e|e
    · exact ix (Inside.trim (B:={B with f := m}) ⟨o.dl,o.dh,o.bl,o.bh,o.cl,e,o.rl,o.rh,o.cb,o.bd,o.dl0⟩) h.1
    exact iy (Inside.trim (B:={B with e := m}) ⟨o.dl,o.dh,o.bl,o.bh,e,o.ch,o.rl,o.rh,o.cb,o.bd,o.dl0⟩) h.2
  | r m x y ix iy =>
    rw [valid] at h
    simp only [Bool.and_eq_true] at h
    rcases le_total (192*r') m with e|e
    · exact ix (Inside.trim (B:={B with R := m}) ⟨o.dl,o.dh,o.bl,o.bh,o.cl,o.ch,o.rl,e,o.cb,o.bd,o.dl0⟩) h.1
    exact iy (Inside.trim (B:={B with r := m}) ⟨o.dl,o.dh,o.bl,o.bh,o.cl,o.ch,e,o.rh,o.cb,o.bd,o.dl0⟩) h.2

end Cover

def initial : Box := ⟨0,792,134,1536,0,1536,64,96⟩

abbrev Covered (B : Box) : Prop := ∃ T : Cover, Cover.valid B T

theorem splitD {B : Box} (m : ℤ)
    (x : Covered ({B with h := m} : Box).trim)
    (y : Covered ({B with l := max B.l m} : Box).trim) : Covered B := by
  obtain ⟨l,hl⟩ := x
  obtain ⟨r,hr⟩ := y
  refine ⟨.d m l r,?_⟩
  simp [Cover.valid,hl,hr]

theorem splitB {B : Box} (m : ℤ)
    (x : Covered ({B with w := m} : Box).trim)
    (y : Covered ({B with v := m} : Box).trim) : Covered B := by
  obtain ⟨l,hl⟩ := x
  obtain ⟨r,hr⟩ := y
  refine ⟨.b m l r,?_⟩
  simp [Cover.valid,hl,hr]

theorem splitC {B : Box} (m : ℤ)
    (x : Covered ({B with f := m} : Box).trim)
    (y : Covered ({B with e := m} : Box).trim) : Covered B := by
  obtain ⟨l,hl⟩ := x
  obtain ⟨r,hr⟩ := y
  refine ⟨.c m l r,?_⟩
  simp [Cover.valid,hl,hr]

theorem splitR {B : Box} (m : ℤ)
    (x : Covered ({B with R := m} : Box).trim)
    (y : Covered ({B with r := m} : Box).trim) : Covered B := by
  obtain ⟨l,hl⟩ := x
  obtain ⟨r,hr⟩ := y
  refine ⟨.r m l r,?_⟩
  simp [Cover.valid,hl,hr]

end ManickamMiklosSinghi.Triple
