import Conjectures.NbKChain

/-! The chain on any prescribed number of vertices: end cliques and four-cliques. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

namespace Chain

abbrev Nodes (a b k : ℕ) := Fin a ⊕ (Fin b ⊕ Fin k × Fin 4)

variable {a b k : ℕ}
def index : Nodes a b k → ℕ
  | .inl _ => 0
  | .inr (.inl _) => k+1
  | .inr (.inr (i, _)) => i.val+1

def port (ha : 4 ≤ a) (hb : 4 ≤ b) (i : ℕ) (j : Fin 4) : Nodes a b k :=
  if i = 0 then .inl (j.castLE ha)
  else if i = k+1 then .inr (.inl (j.castLE hb))
  else if hi : i-1 < k then .inr (.inr (⟨i-1,hi⟩,j)) else .inl (j.castLE ha)

theorem index_port (ha : 4 ≤ a) (hb : 4 ≤ b) (i : ℕ) (hi : i ≤ k+1) (j : Fin 4) :
    index (k := k) (port ha hb i j) = i := by
  unfold port
  split_ifs <;> simp only [index] <;> omega

theorem port_inj (ha : 4 ≤ a) (hb : 4 ≤ b) (i : ℕ) :
    Function.Injective (port (k := k) ha hb i) := by
  intro x y he
  unfold port at he
  split_ifs at he <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    true_and, Fin.ext_iff, Fin.val_castLE] at he <;> exact Fin.ext he

def exampleChain (ha : 4 ≤ a) (hb : 4 ≤ b) (k : ℕ) : Chain (Nodes a b k) k where
  level := index
  left i := port ha hb i 0
  right i := port ha hb i 1
  top := by
    rintro (x | x | ⟨i,j⟩) <;> simp [index] <;> omega
  ll i hi := index_port ha hb i hi _
  lr i hi := index_port ha hb i hi _
  diff i _ := (port_inj ha hb i).ne (by decide : (0 : Fin 4) ≠ 1)

theorem end_size (ha : 4 ≤ a) (hb : 4 ≤ b) (k : ℕ) :
    ((exampleChain ha hb k).cell 0).card = a ∧
    ((exampleChain ha hb k).cell (k+1)).card = b := by
  let L : Fin a → Nodes a b k := Sum.inl
  let R : Fin b → Nodes a b k := fun x => .inr (.inl x)
  have hl : (exampleChain ha hb k).cell 0 = univ.image L := by
    ext x
    rw [mem]
    change index x = 0 ↔ _
    rcases x with (x | x | ⟨i,j⟩) <;> simp [index, L]
  have hr : (exampleChain ha hb k).cell (k+1) = univ.image R := by
    ext x
    rw [mem]
    change index x = k+1 ↔ _
    rcases x with (x | x | ⟨i,j⟩) <;> simp [index, R] <;> omega
  have li : Function.Injective L := by intro x y h; simpa [L] using h
  have ri : Function.Injective R := by intro x y h; simpa [R] using h
  rw [hl, hr, card_image_of_injective _ li, card_image_of_injective _ ri]
  simp

theorem mid_size (ha : 4 ≤ a) (hb : 4 ≤ b) (i : ℕ) (hi : i < k) :
    ((exampleChain ha hb k).cell (i+1)).card = 4 := by
  let M : Fin 4 → Nodes a b k := fun j => .inr (.inr (⟨i,hi⟩,j))
  have hm : (exampleChain ha hb k).cell (i+1) = univ.image M := by
    ext x
    rw [mem]
    change index x = i+1 ↔ _
    rcases x with (x | x | ⟨z,j⟩)
    · simp [index, M]
    · simp [index, M]; omega
    · simp [index, M, Fin.ext_iff, eq_comm]
  have mi : Function.Injective M := by intro x y h; simpa [M] using h
  rw [hm, card_image_of_injective _ mi]
  simp

end Chain

end Net
end NbK

