import Conjectures.SolusStableHypersimplex.Tokens
import Conjectures.SolusStableHypersimplex.Windows
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Sorted multiplicity lists and the window constraints. -/
noncomputable section
namespace SolusStableHypersimplex.Transfer

open Finset
variable {n r t w a b m : ℕ} {s : Bool} {y z : Seq}

def bag (m : ℕ) (y : Seq) : Multiset ℕ := (Multiset.range m).map y

theorem mem_bag : a ∈ bag m y ↔ ∃ i < m, y i = a := by
  simp [bag]

theorem bag_card : (bag m y).card = m := by simp [bag]

def freq (m : ℕ) (y : Seq) (a : ℕ) := (bag m y).count a

theorem freq_sum (m : ℕ) (y : Seq) (a : ℕ) :
    freq m y a = ∑ i ∈ range m, if a = y i then 1 else 0 := by
  rw [← card_filter]
  simp only [freq,bag,Multiset.count_map,Finset.card,filter_val,range_val]

private theorem as_list (m : ℕ) (y : Seq) :
    bag m y = ↑((List.range m).map y) := by
  rw [bag,← Multiset.coe_range,Multiset.map_coe]

private theorem ordered (h : rising s (m-1) y) :
    ((List.range m).map y).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ hj hij
  simp only [List.length_map,List.length_range] at hj
  simpa using mono h hij.le (by omega)

theorem same (h : rising s (m-1) y) (g : rising s (m-1) z)
    (e : bag m y = bag m z) (i : ℕ) (hi : i < m) : y i = z i := by
  rw [as_list,as_list] at e
  have E := List.Perm.eq_of_pairwise' (ordered h) (ordered g) (Multiset.coe_eq_coe.mp e)
  have he := congrArg (fun l : List ℕ => l[i]?) E
  simpa [List.getElem?_eq_getElem,hi] using he

theorem enumerate (l : Multiset ℕ) (hl : l.card=m) :
    ∃ y : Seq, rising false (m-1) y ∧ (∀ i, m ≤ i → y i=0) ∧ bag m y = l := by
  let L := l.sort (· ≤ ·)
  have e : L.length = m := (Multiset.length_sort ..).trans hl
  let y : Seq := fun i => if h : i<L.length then L[i] else 0
  have b (i : ℕ) (hi : i<L.length) : y i = L[i] := by simp [y,hi]
  refine ⟨y,?_,?_,?_⟩
  · intro i hi
    have H := List.pairwise_iff_getElem.mp (show L.Pairwise (· ≤ ·) from
      Multiset.pairwise_sort ..) i (i+1) (by omega) (by omega) (by omega)
    rw [b _ (by omega),b _ (by omega)]
    exact H
  · intro i hi; simp [y,show ¬ i<L.length by omega]
  · have eq : (List.range m).map y = L := by
      apply List.ext_getElem
      · simp [e]
      · intro i _ hi
        simpa using b i hi
    rw [as_list,eq]
    exact Multiset.sort_eq ..

theorem realize (f : ℕ → ℕ) (H : ∑ a ∈ range n, f a = m) :
    ∃ y : Seq, rising false (m-1) y ∧ (∀ i, m ≤ i → y i=0) ∧
      (∀ i < m, y i < n) ∧ ∀ a < n, freq m y a = f a := by
  let l := ∑ a ∈ range n, Multiset.replicate (f a) a
  obtain ⟨y,h,p,e⟩ := enumerate l (show l.card=m by simp [l,Multiset.card_sum,H])
  refine ⟨y,h,p,?_,?_⟩
  · intro i hi
    have hy : y i ∈ l := e ▸ (mem_bag.mpr ⟨i,hi,rfl⟩ : y i ∈ bag m y)
    obtain ⟨a,ha,hy⟩ := Multiset.mem_sum.mp hy
    have eq := Multiset.eq_of_mem_replicate hy
    exact eq.symm ▸ mem_range.mp ha
  · intro a ha
    rw [freq,e]
    simp [l,Multiset.count_sum',Multiset.count_replicate,ha]

theorem unique (h : Sorted n r t s y) (g : Sorted n r t s z)
    (e : ∀ a < n, freq (2*t) y a = freq (2*t) z a) : y=z := by
  have H : bag (2*t) y = bag (2*t) z := by
    apply Multiset.ext.mpr
    intro a
    by_cases ha : a<n
    · exact e a ha
    have q : a ∉ bag (2*t) y := by
      rw [mem_bag]; rintro ⟨i,hi,rfl⟩; exact ha (h.bd _ hi)
    have p : a ∉ bag (2*t) z := by
      rw [mem_bag]; rintro ⟨i,hi,rfl⟩; exact ha (g.bd _ hi)
    simp [q,p]
  funext i
  by_cases hi : i < 2*t
  · exact same h.rise g.rise H i hi
  rw [h.pad i (by omega),g.pad i (by omega)]

theorem in_window (ha : a<n) (hw : w≤n) :
    b ∈ window n w a ↔ b<n ∧ ((a≤b ∧ b<a+w) ∨ b+n<a+w) := by
  unfold window
  split <;> simp only [mem_sdiff,mem_range,mem_union] <;> omega

theorem not_both (ha : a<n) (hw : w≤n) {x z : ℕ} (h : x+w≤z)
    (g : z+w≤x+n) (hx : x∈window n w a) (hz : z∈window n w a) : False := by
  rw [in_window ha hw] at hx hz; omega

theorem window_mass (p : Finset ℕ) (m : ℕ) (y : Seq) :
    ∑ a ∈ p, freq m y a = ((range m).filter fun i => y i ∈ p).card := by
  simp only [freq_sum,card_filter]
  rw [sum_comm]
  simp

/-- A forbidden short pair would put t+1 successive tokens in one window,
possibly across the cut. This includes coincident tokens. -/
theorem separated (hw : w≤n) (h : rising false (2*t-1) y)
    (bd : ∀ i < 2*t, y i < n)
    (cap : ∀ a < n, ∑ b ∈ window n w a, freq (2*t) y b ≤ t)
    (i : ℕ) (hi : i<t) : y i+w ≤ y (i+t) ∧ y (i+t)+w ≤ y i+n := by
  have H (a : ℕ) (ha : a<n) (p : Finset ℕ) (c : p.card = t+1)
      (hp : ∀ l ∈ p, l<2*t ∧ y l ∈ window n w a) : False := by
    have b := cap a ha
    rw [window_mass] at b
    have e : p ⊆ (range (2*t)).filter fun l => y l ∈ window n w a :=
      fun l hl => mem_filter.mpr ⟨mem_range.mpr (hp l hl).1,(hp l hl).2⟩
    have := card_le_card e; omega
  have a := bd i (by omega)
  have b := bd (i+t) (by omega)
  constructor
  · by_contra e
    apply H _ a (Icc i (i+t)) (by rw [Nat.card_Icc]; omega)
    intro l hl
    obtain ⟨x,z⟩ := mem_Icc.mp hl
    have f := mono h x (by omega)
    have g := mono h z (by omega)
    rw [in_window a hw]; omega
  · by_contra e
    apply H _ b (range (i+1) ∪ Ico (i+t) (2*t))
    · rw [card_union_of_disjoint,card_range,Nat.card_Ico]
      · omega
      apply disjoint_left.mpr
      intro l u v; simp only [mem_range,mem_Ico] at *; omega
    intro l hl
    rw [in_window b hw]
    simp only [mem_union,mem_range,mem_Ico] at hl
    rcases hl with u|⟨u,v⟩
    · have f := mono h (Nat.le_of_lt_succ u) (by omega); omega
    · have f := mono h u (by omega)
      have := bd l v; omega


theorem split_sum {R : Type} [AddCommMonoid R] (f : ℕ → R) (t : ℕ) :
    ∑ i ∈ range (2*t), f i = ∑ i ∈ range t, (f i + f (i+t)) := by
  rw [two_mul,sum_range_add,sum_add_distrib]
  simp only [Nat.add_comm t]

theorem cap (h : Sorted n r t s y) (ha : a<n) (hw : r+δ s ≤ n) :
    ∑ b ∈ window n (r+δ s) a, freq (2*t) y b ≤ t := by
  rw [window_mass,card_filter,split_sum]
  have e : (∑ _i ∈ range t, (1:ℕ)) = t := by simp
  refine le_trans ?_ e.le
  apply sum_le_sum
  intro i hi
  have b := h.sep i (mem_range.mp hi)
  have := not_both ha hw (x:=y i) (z:=y (i+t)) (by omega) (by omega)
  split_ifs <;> first | omega | tauto

private theorem toSet (h : Sorted n r t true y) :
    (range (2*t)).image y ⊆ range n ∧
    ((range (2*t)).image y).card=2*t ∧
    ∀ a, freq (2*t) y a = if a ∈ (range (2*t)).image y then 1 else 0 := by
  have lt (i j : ℕ) (hij : i<j) (hj : j<2*t) : y i < y j :=
    le_trans (h.rise i (by omega)) (h.le hij hj)
  have inj : Set.InjOn y ↑(range (2*t)) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with hij|hij|hij
    · exact ((lt i j hij (mem_range.mp hj)).ne e).elim
    · exact hij
    · exact ((lt j i hij (mem_range.mp hi)).ne e.symm).elim
  refine ⟨?_,by rw [card_image_of_injOn inj,card_range],?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (h.bd _ (mem_range.mp hi))
  · intro a
    rw [freq_sum]
    split
    next ha =>
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rw [sum_eq_single_of_mem i hi]
      · simp
      · intro j hj ne
        exact ite_eq_right (fun e => ne (inj hj hi e.symm))
    next ha =>
      apply sum_eq_zero
      exact fun i hi => ite_eq_right (fun e => ha (mem_image.mpr ⟨i,hi,e.symm⟩))

private theorem sum_inds (p q : Finset ℕ) :
    (∑ a ∈ q, if a ∈ p then 1 else 0) = (p ∩ q).card := by
  rw [← card_filter]
  congr 1; ext a; simp [and_comm]

private theorem win_surj (hw : r+1≤n) {p : Finset ℕ} (hp : p ∈ windowSets n r t) :
    ∃ y ∈ tokens n r t true, (range (2*t)).image y = p := by
  obtain ⟨b,e,c⟩ := show p⊆range n ∧ p.card=2*t ∧
      ∀ a : Fin n, (p ∩ window n (r+1) a.val).card ≤ t by
    simpa [windowSets] using hp
  obtain ⟨y,h,pad,bd,f⟩ := realize (n:=n) (fun a => if a ∈ p then 1 else 0)
    (show (∑ a ∈ range n, if a ∈ p then 1 else 0) = 2*t by
      rw [sum_inds,inter_eq_left.mpr b,e])
  have g : (range (2*t)).image y = p := by
    ext a
    by_cases ha : a<n
    · have eq := f a ha
      have m : a∈(range (2*t)).image y ↔ 0 < freq (2*t) y a := by
        simp [freq,mem_bag,Multiset.count_pos]
      rw [m,eq]
      split <;> simp_all only [Nat.zero_lt_one,lt_self_iff_false]
    · constructor
      · intro hm
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
        exact (ha (bd i (mem_range.mp hi))).elim
      exact fun hm => (ha (mem_range.mp (b hm))).elim
  have inj : Set.InjOn y ↑(range (2*t)) := by
    apply injOn_of_card_image_eq
    rw [g,card_range,e]
  refine ⟨y,mem_tokens.mpr ⟨bd,pad,?_,?_⟩,g⟩
  · intro i hi
    have H : y i ≤ y (i+1) := h i hi
    have N : y i ≠ y (i+1) := fun eq =>
      Nat.ne_of_lt (by omega : i < i+1) (inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq)
    exact lt_of_le_of_ne H N
  · have H (a : ℕ) (ha : a<n) : ∑ l ∈ window n (r+1) a, freq (2*t) y l ≤ t := by
      have eq := sum_congr (s₁:=window n (r+1) a) rfl
        (fun l hl => f l ((in_window ha hw).mp hl).1)
      rw [eq,sum_inds]; exact c ⟨a,ha⟩
    intro i hi
    have z := separated hw h bd H i hi
    change y i + r + 1 ≤ y (i+t) ∧ y (i+t) + r + 1 ≤ y i + n
    omega

theorem count_windows (hw : r+1≤n) (t : ℕ) :
    (tokens n r t true).card = windowCount n r t := by
  unfold windowCount
  apply card_bij (fun y _ => (range (2*t)).image y)
  · intro y hy
    have h := mem_tokens.mp hy
    obtain ⟨b,e,f⟩ := toSet h
    refine mem_filter.mpr ⟨mem_powerset.mpr b,e,fun a => ?_⟩
    rw [← sum_inds]
    simp_rw [← f]
    exact cap h a.isLt hw
  · intro y hy z hz eq
    have a := mem_tokens.mp hy
    have b := mem_tokens.mp hz
    exact unique a b fun i _ => by rw [(toSet a).2.2,(toSet b).2.2,eq]
  · intro p hp
    obtain ⟨y,h,e⟩ := win_surj hw hp
    exact ⟨y,h,e⟩

end SolusStableHypersimplex.Transfer
