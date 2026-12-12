import Conjectures.NbKHall

/-! A tight assignment and its integer interval labels. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block
namespace Pair
open Assignment


def fee (i j : Idx S a b) : ℤ := if row i = col j then -1 else 0

structure Match (G : Net V) (S : Finset V) (a b : V) where
  f : Equiv.Perm (Idx S a b)
  L : V → ℤ
  R : V → ℤ
  ne : a ≠ b
  nonadj : b ∉ G.N a
  feasible : ∀ i j : Idx S a b, j ∈ slots G S a b i → L (col j) - R (row i) ≤ fee i j
  allowed : ∀ i, f i ∈ slots G S a b i
  tight : ∀ i, L (col (f i)) - R (row i) = fee i (f i)

theorem build (h : Zone G s t S a b) (atc : Atomic G S a b) (he : b ∉ G.N a) :
    Nonempty (Match G S a b) := by
  obtain ⟨l,r,f,hl,ht⟩ := dual (hall h atc) fee (by
    intro i j _; unfold fee; split <;> norm_num)
  have tail (i j : Idx S a b) (eq : row i = row j) : r i ≤ r j := by
    have hu := hl j (f i) (by rw [mem_slots,← eq]; exact (mem_slots _ _).mp (ht i).1)
    rw [fee,← eq,← fee] at hu
    linarith only [hu,(ht i).2]
  have head' (i j : Idx S a b) (eq : col i = col j) : l i ≤ l j := by
    let k := f.symm j
    have hk : f k = j := f.apply_symm_apply _
    have hj := ht k
    rw [hk] at hj
    have hu := hl k i (by rw [mem_slots,eq]; exact (mem_slots _ _).mp hj.1)
    rw [fee,eq,← fee] at hu
    linarith only [hu,hj.2]
  let index (x : V) : Idx S a b :=
    if hx : x ∈ Core S a b then Sum.inl ⟨x,hx⟩ else Sum.inr 0
  have hrow (i : Idx S a b) : row (index (row i)) = row i := by
    cases i with
    | inl z => change row (index z.val) = z.val; unfold index; rw [dif_pos z.property]; rfl
    | inr j => simp [index,row,Core]
  have hcol (i : Idx S a b) : col (index (col i)) = col i := by
    cases i with
    | inl z => change col (index z.val) = z.val; unfold index; rw [dif_pos z.property]; rfl
    | inr j => simp [index,col,Core]
  have hr (i : Idx S a b) : r (index (row i)) = r i :=
    le_antisymm (tail _ _ (hrow i)) (tail _ _ (hrow i).symm)
  have hc (i : Idx S a b) : l (index (col i)) = l i :=
    le_antisymm (head' _ _ (hcol i)) (head' _ _ (hcol i).symm)
  refine ⟨⟨f,fun x => l (index x),fun x => r (index x),h.ne,he,?_,fun i => (ht i).1,?_⟩⟩
  · intro i j hj
    change l (index (col j)) - r (index (row i)) ≤ _
    rw [hr,hc]; exact hl i j hj
  · intro i
    change l (index (col (f i))) - r (index (row i)) = _
    rw [hr,hc]; exact (ht i).2

theorem row_mem (i : Idx S a b) : row i ∈ Core S a b ∨ row i = a := by
  cases i with
  | inl z => exact Or.inl z.property
  | inr _ => exact Or.inr rfl

theorem col_mem (i : Idx S a b) : col i ∈ Core S a b ∨ col i = b := by
  cases i with
  | inl z => exact Or.inl z.property
  | inr _ => exact Or.inr rfl

theorem row_inj {i j : Idx S a b} (eq : row i = row j) (hn : row i ≠ a) : i = j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact (hn eq).elim
  · exact (hn rfl).elim
  · exact (hn rfl).elim

theorem col_inj {i j : Idx S a b} (eq : col i = col j) (hn : col i ≠ b) : i = j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact (hn eq).elim
  · exact (hn rfl).elim
  · exact (hn rfl).elim

namespace Match
variable (p : Match G S a b)

def idle (x : V) := ∃ i, row i = x ∧ col (p.f i) = x
def A := (Core S a b).filter (fun x => ¬p.idle x)
def I := (Core S a b).filter p.idle

theorem dis : Disjoint p.A p.I := by
  exact disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2 (mem_filter.mp h').2

theorem union : p.A ∪ p.I = Core S a b := by
  ext x; simp [A,I]; tauto

theorem act (hx : x ∈ p.A) : x ∈ S ∧ x ≠ a ∧ x ≠ b := interior (mem_filter.mp hx).1
theorem rest (hx : x ∈ p.I) : x ∈ S ∧ x ≠ a ∧ x ≠ b := interior (mem_filter.mp hx).1

theorem length (hx : x ∈ Core S a b) : p.L x < p.R x := by
  let i : Idx S a b := Sum.inl ⟨x,hx⟩
  have h := p.feasible i i ((mem_slots _ _).mpr (Or.inl rfl))
  change p.L x - p.R x ≤ (if x = x then -1 else 0) at h
  simp at h; omega

theorem short (hx : x ∈ p.I) : p.R x = p.L x + 1 := by
  obtain ⟨i,hi,hj⟩ := (mem_filter.mp hx).2
  have he := p.tight i
  rw [fee,hi,hj,if_pos rfl] at he
  omega

theorem touch (hx : x ∈ Core S a b) (hy : y ∈ Core S a b) (he : y ∈ G.N x) :
    p.L y ≤ p.R x := by
  let i : Idx S a b := Sum.inl ⟨x,hx⟩
  let j : Idx S a b := Sum.inl ⟨y,hy⟩
  have h := p.feasible i j ((mem_slots _ _).mpr (Or.inr he))
  change p.L y - p.R x ≤ (if x = y then -1 else 0) at h
  split at h <;> omega

theorem start (hx : x ∈ Core S a b) (he : x ∈ G.N a) : p.L x ≤ p.R a := by
  let j : Idx S a b := Sum.inl ⟨x,hx⟩
  have h := p.feasible (.inr 0) j ((mem_slots _ _).mpr (Or.inr he))
  change p.L x - p.R a ≤ (if a = x then -1 else 0) at h
  split at h <;> omega

theorem stop (hx : x ∈ Core S a b) (he : x ∈ G.N b) : p.L b ≤ p.R x := by
  let i : Idx S a b := Sum.inl ⟨x,hx⟩
  have h := p.feasible i (.inr 0) ((mem_slots _ _).mpr (Or.inr (G.sym he)))
  change p.L b - p.R x ≤ (if x = b then -1 else 0) at h
  split at h <;> omega

theorem step (i : Idx S a b) (hne : row i ≠ col (p.f i)) :
    col (p.f i) ∈ G.N (row i) ∧ p.L (col (p.f i)) = p.R (row i) := by
  have eq := p.tight i
  rw [fee,if_neg hne] at eq
  exact ⟨((mem_slots _ _).mp (p.allowed i)).resolve_left hne,sub_eq_zero.mp eq⟩

theorem distinct (i : Idx S a b) (hi : row i = a) : col (p.f i) ≠ b := by
  intro hj
  have h := (mem_slots _ _).mp (p.allowed i)
  rw [hi,hj] at h
  exact p.nonadj (h.resolve_left p.ne)

theorem comes (i : Idx S a b) (hi : row i = a) :
    col (p.f i) ∈ p.A ∧ col (p.f i) ∈ G.N a := by
  have hx := (col_mem (p.f i)).resolve_right (p.distinct i hi)
  have hn : row i ≠ col (p.f i) := by rw [hi]; exact Ne.symm (interior hx).2.1
  refine ⟨mem_filter.mpr ⟨hx,?_⟩,by have hh := (p.step i hn).1; rwa [hi] at hh⟩
  rintro ⟨j,hj,hk⟩
  have he := p.f.injective (col_inj hk (by rw [hk]; exact (interior hx).2.2))
  subst j
  exact hn hj

theorem goes (j : Idx S a b) (hj : col j = b) :
    row (p.f.symm j) ∈ p.A ∧ row (p.f.symm j) ∈ G.N b := by
  let i := p.f.symm j
  have ht : col (p.f i) = b := by simp [i,hj]
  have hx := (row_mem i).resolve_right (fun hi => p.distinct i hi ht)
  have hn : row i ≠ col (p.f i) := by rw [ht]; exact (interior hx).2.2
  have he := G.sym (p.step i hn).1
  rw [ht] at he
  refine ⟨mem_filter.mpr ⟨hx,?_⟩,he⟩
  rintro ⟨k,hk,hk'⟩
  have heq : i = k := row_inj hk.symm (interior hx).2.1
  subst k
  exact hn hk'.symm

end Match
end Pair
end Block
end Net
end NbK
