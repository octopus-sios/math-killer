import Conjectures.NbKSufficiency

/-! Explicit chain construction, all orders sufficiently large. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- Cells indexed from 0 to k+1, with distinct left and right ports. -/
structure Chain (V : Type*) (k : ℕ) where
  level : V → ℕ
  left : ℕ → V
  right : ℕ → V
  top : ∀ x, level x ≤ k+1
  ll : ∀ i, i ≤ k+1 → level (left i) = i
  lr : ∀ i, i ≤ k+1 → level (right i) = i
  diff : ∀ i, i ≤ k+1 → left i ≠ right i

namespace Chain
variable {k : ℕ} (C : Chain V k)

def cell (i : ℕ) := univ.filter (fun x => C.level x = i)
@[simp] theorem mem (i : ℕ) (x : V) : x ∈ C.cell i ↔ C.level x = i := by simp [cell]

def link (x y : V) := C.level x + 1 = C.level y ∧
  x = C.right (C.level x) ∧ y = C.left (C.level y)

open scoped Classical in
def neigh (x : V) := univ.filter (fun y =>
  (C.level x = C.level y ∧ x ≠ y) ∨ C.link x y ∨ C.link y x)

theorem adj (x y : V) : y ∈ C.neigh x ↔
    (C.level x = C.level y ∧ x ≠ y) ∨ C.link x y ∨ C.link y x := by simp [neigh]

theorem edge (i : ℕ) (hi : i ≤ k) : C.left (i+1) ∈ C.neigh (C.right i) := by
  rw [adj]
  exact Or.inr (Or.inl (by simp [link, C.ll _ (show i+1 ≤ k+1 by omega),
    C.lr _ (show i ≤ k+1 by omega)]))

theorem connect (P : V → Prop) (s : V) (hs : P s)
    (step : ∀ x y, P x → y ∈ C.neigh x → P y) : ∀ t, P t := by
  have move (x y : V) (hx : P x) (h : C.level x = C.level y) : P y := by
    by_cases he : x = y
    · exact he ▸ hx
    exact step x y hx ((C.adj _ _).mpr (Or.inl ⟨h, he⟩))
  have symm (x y : V) (hy : y ∈ C.neigh x) : x ∈ C.neigh y := by
    rw [adj] at hy ⊢
    rcases hy with ⟨h, hn⟩ | he | he
    · exact Or.inl ⟨h.symm, Ne.symm hn⟩
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl he)
  have down (i : ℕ) (x : V) (hi : C.level x = i) (hx : P x) : P (C.left 0) := by
    induction i generalizing x with
    | zero => exact move _ _ hx (hi.trans (C.ll _ (by omega)).symm)
    | succ i ih =>
      have hi' := C.top x
      have hh := move x (C.left (i+1)) hx (hi.trans (C.ll _ (by omega)).symm)
      exact ih (C.right i) (C.lr _ (by omega)) (step _ _ hh (symm _ _ (C.edge i (by omega))))
  have up (i : ℕ) (hi : i ≤ k+1) : P (C.left i) := by
    induction i with
    | zero => exact down _ s rfl hs
    | succ i ih =>
      have hh := move (C.left i) (C.right i) (ih (by omega))
        ((C.ll _ (by omega)).trans (C.lr _ (by omega)).symm)
      exact step _ _ hh (C.edge i (by omega))
  intro t
  exact move _ _ (up _ (C.top t)) (C.ll _ (C.top t))

def net : Net V where
  N := C.neigh
  simple x := by simp [adj, link]
  sym := by
    intro x y hy
    rw [adj] at hy ⊢
    rcases hy with ⟨h, hn⟩ | he | he
    · exact Or.inl ⟨h.symm, Ne.symm hn⟩
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl he)
  conn := C.connect

theorem same (i : ℕ) {x : V} (hx : x ∈ C.cell i) :
    C.cell i ∩ C.net.N x = (C.cell i).erase x := by
  rw [mem] at hx
  ext y
  change y ∈ C.cell i ∩ C.neigh x ↔ _
  rw [mem_inter, mem_erase, mem, adj]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨fun he => C.net.simple x (show x ∈ C.neigh x from he ▸ ((C.adj x y).mpr h)), hy⟩
  · rintro ⟨hn,hy⟩
    exact ⟨hy, Or.inl ⟨hx.trans hy.symm, Ne.symm hn⟩⟩

theorem admissible (big : ∀ i ≤ k+1, 4 ≤ (C.cell i).card) : C.net.Admissible := by
  have hi (x : V) : 3 ≤ (C.net.N x).card := by
    have hm := (C.mem (C.level x) x).mpr rfl
    have hc := card_le_card (inter_subset_right : C.cell (C.level x) ∩ C.net.N x ⊆ C.net.N x)
    rw [C.same _ hm, card_erase_of_mem hm] at hc
    have hb := big _ (C.top x)
    omega
  exact ⟨fun x => le_trans (by decide : 2 ≤ 3) (hi x), C.left 0, hi _⟩

theorem loss_cell (i : ℕ) {s : V} (hs : s ∈ C.cell i) :
    C.net.loss (C.cell i) s = 2 * (C.cell i).card := by
  have he (x : V) (hx : x ∈ C.cell i) :
      ((C.cell i ∩ C.net.N x).card : ℝ) = ((C.cell i).card : ℝ) - 1 := by
    rw [C.same i hx, card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x,hx⟩), Nat.cast_one]
  rw [loss, internalVol, sum_congr rfl he, he s hs, sum_const, nsmul_eq_mul]
  ring

theorem bridge (i : ℕ) (hi : i ≤ k) :
    C.net.Bridge (C.left 0) (C.right (k+1)) (C.right i) (C.left (i+1)) := by
  let p (x : V) : ℝ := if C.level x ≤ i then 1 else 0
  refine ⟨C.edge i hi, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [p, C.ll 0 (by omega)]
  · simp [p, C.lr (k+1) le_rfl, show ¬k+1 ≤ i by omega]
  · simp [p, C.lr i (by omega)]
  · simp [p, C.ll (i+1) (by omega)]
  · intro x; unfold p; split <;> simp
  intro x y hy hn
  have sep : ¬(C.level x ≤ i ↔ C.level y ≤ i) := by
    intro he
    apply hn
    simp only [p, he]
  rcases (C.adj x y).mp hy with ⟨h, _⟩ | ⟨h, hx, hy'⟩ | ⟨h, hy', hx⟩
  · omega
  · left
    rw [show C.level x = i by omega] at hx
    rw [show C.level y = i+1 by omega] at hy'
    exact ⟨hx,hy'⟩
  · right
    rw [show C.level x = i+1 by omega] at hx
    rw [show C.level y = i by omega] at hy'
    exact ⟨hx,hy'⟩

theorem neighbors (i : ℕ) (hi : i < k) {x : V} (hx : C.level x = i+1) (y : V) :
    y ∈ C.net.N x ↔ (y ∈ C.cell (i+1) ∧ y ≠ x) ∨
      (x = C.right (i+1) ∧ y = C.left (i+2)) ∨
      (x = C.left (i+1) ∧ y = C.right i) := by
  change y ∈ C.neigh x ↔ _
  rw [adj, mem]
  simp only [link, hx]
  constructor
  · rintro (⟨he, hn⟩ | ⟨he, h1, h2⟩ | ⟨he, h1, h2⟩)
    · exact Or.inl ⟨he.symm, Ne.symm hn⟩
    · exact Or.inr (Or.inl ⟨h1, by rw [he.symm] at h2; exact h2⟩)
    · exact Or.inr (Or.inr ⟨h2, by rw [Nat.succ.inj he] at h1; exact h1⟩)
  · rintro (⟨he, hn⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact Or.inl ⟨he.symm, Ne.symm hn⟩
    · exact Or.inr (Or.inl (by simp [C.ll (i+2) (by omega), h1]))
    · exact Or.inr (Or.inr (by simp [C.lr i (by omega), h1]))

theorem tile (i : ℕ) (hi : i < k) (hc : (C.cell (i+1)).card = 4) :
    ∃ p : Tile V, C.net.Good (C.left 0) (C.right (k+1)) p ∧ p.body = C.cell (i+1) := by
  let a := C.left (i+1)
  let b := C.right (i+1)
  let S := C.cell (i+1)
  have ha : C.level a = i+1 := C.ll _ (by omega)
  have hb : C.level b = i+1 := C.lr _ (by omega)
  have ma : a ∈ S := (C.mem _ _).mpr ha
  have mb : b ∈ S := (C.mem _ _).mpr hb
  have ab : a ≠ b := C.diff _ (by omega)
  have mbe : b ∈ S.erase a := mem_erase.mpr ⟨ab.symm, mb⟩
  have h2 : ((S.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem mbe, card_erase_of_mem ma, show S.card = 4 from hc]
  obtain ⟨u,v,uv,he⟩ := card_eq_two.mp h2
  have hs : C.cell (i+1) = {a,b,u,v} := by
    change S = _
    rw [← he, insert_erase mbe, insert_erase ma]
  have mu : u ∈ (S.erase a).erase b := by rw [he]; simp
  have mv : v ∈ (S.erase a).erase b := by rw [he]; simp
  obtain ⟨ub, mu⟩ := mem_erase.mp mu
  obtain ⟨ua, mu⟩ := mem_erase.mp mu
  obtain ⟨vb, mv⟩ := mem_erase.mp mv
  obtain ⟨va, mv⟩ := mem_erase.mp mv
  have hu := (C.mem (i+1) u).mp mu
  have hv := (C.mem (i+1) v).mp mv
  let p : Tile V := ⟨a,b,u,v,C.right i,C.left (i+2)⟩
  have hp : p.body = C.cell (i+1) := hs.symm
  refine ⟨p, ⟨ab, Ne.symm ua, Ne.symm va, Ne.symm ub, Ne.symm vb, uv, ?_, ?_, ?_, ?_, ?_,
    ?_, C.bridge i (by omega), C.bridge (i+1) (by omega)⟩, hp⟩
  · rw [hp, mem]
    exact (show C.level (C.right i) ≠ i+1 by rw [C.lr i (by omega)]; omega)
  · rw [hp, mem]
    exact (show C.level (C.left (i+2)) ≠ i+1 by rw [C.ll (i+2) (by omega)]; omega)
  · change C.net.N a = {b,u,v,C.right i}
    ext y
    rw [C.neighbors i hi ha, hs]
    change (y ∈ ({a,b,u,v} : Finset V) ∧ y ≠ a) ∨
      (a = b ∧ y = C.left (i+2)) ∨ (a = a ∧ y = C.right i) ↔ _
    by_cases ey : y = a
    · subst y; simp [ab, Ne.symm ua, Ne.symm va]
    · simp [ab, ey, or_assoc]
  · change C.net.N b = {a,u,v,C.left (i+2)}
    ext y
    rw [C.neighbors i hi hb, hs]
    change (y ∈ ({a,b,u,v} : Finset V) ∧ y ≠ b) ∨
      (b = b ∧ y = C.left (i+2)) ∨ (b = a ∧ y = C.right i) ↔ _
    by_cases ey : y = b
    · subst y; simp [ab.symm, Ne.symm ub, Ne.symm vb]
    · simp [ab.symm, ey, or_assoc]
  · change C.net.N u = {a,b,v}
    ext y
    rw [C.neighbors i hi hu, hs]
    change (y ∈ ({a,b,u,v} : Finset V) ∧ y ≠ u) ∨
      (u = b ∧ y = C.left (i+2)) ∨ (u = a ∧ y = C.right i) ↔ _
    by_cases ey : y = u
    · subst y; simp [ua, ub, uv]
    · simp [ua, ub, ey]
  · change C.net.N v = {a,b,u}
    ext y
    rw [C.neighbors i hi hv, hs]
    change (y ∈ ({a,b,u,v} : Finset V) ∧ y ≠ v) ∨
      (v = b ∧ y = C.left (i+2)) ∨ (v = a ∧ y = C.right i) ↔ _
    by_cases ey : y = v
    · subst y; simp [va, vb, uv.symm]
    · simp [va, vb, ey]

end Chain

end Net
end NbK

