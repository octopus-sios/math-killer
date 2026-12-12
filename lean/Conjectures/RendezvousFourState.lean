import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Four-state rendezvous: complete deterministic automata acting on the right.
The Frankl–Pin argument below uses ordered pairs and allows a linear error.
See results/rendezvous-four-state/PROOF.md for context and references.
-/

open Finset
open scoped Classical
noncomputable section
namespace RendezvousFourState

variable {Q α I : Type*} [Fintype Q]

section Interpolation

-- A relation annihilating the rectangular monomial grid also annihilates
-- products of factors cutting out forbidden endpoints.
omit [Fintype Q] in
private lemma annihilate [Fintype I] (x y c : I → ℚ) (e : Q → ℚ)
    (B : Finset Q) (k : ℕ)
    (h : ∀ a b : ℕ, a ≤ k → b ≤ k → ∑ i, c i * (x i ^ a * y i ^ b) = 0)
    (a b : ℕ) (ha : a + #B ≤ k) (hb : b + #B ≤ k) :
    ∑ i, c i * (x i ^ a * y i ^ b) *
      ∏ t ∈ B, ((x i - e t) * (y i - e t)) = 0 := by
  induction B using Finset.induction_on generalizing a b with
  | empty => simpa using h a b (by simpa using ha) (by simpa using hb)
  | @insert t B ht ih =>
    rw [card_insert_of_notMem ht] at ha hb
    let f := fun (a b : ℕ) (i : I) => c i * (x i ^ a * y i ^ b) *
      ∏ t ∈ B, ((x i - e t) * (y i - e t))
    trans ∑ i, (f (a+1) (b+1) i - e t * f (a+1) b i -
      e t * f a (b+1) i + e t ^ 2 * f a b i)
    · apply sum_congr rfl
      intro i _
      simp only [f, prod_insert ht, pow_succ]
      ring
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, f]
    rw [ih (a+1) (b+1) (by omega) (by omega),
        ih (a+1) b (by omega) (by omega), ih a (b+1) (by omega) (by omega),
        ih a b (by omega) (by omega)]
    simp

private lemma frankl [Fintype I] (p : I → Q × Q) (d : I → ℕ) (k : ℕ)
    (hinj : Function.Injective p) (hne : ∀ i, (p i).1 ≠ (p i).2)
    (hw : ∀ i, ∃ A : Finset Q, Fintype.card Q ≤ #A + k ∧
      (p i).1 ∈ A ∧ (p i).2 ∈ A ∧
      ∀ j, d j ≤ d i → (p j).1 ∈ A → (p j).2 ∈ A →
        p j = p i ∨ p j = (p i).swap) :
    Fintype.card I ≤ (k + 2)^2 := by
  let e : Q → ℚ := fun t => ((Fintype.equivFin Q t).val : ℚ)
  have he : Function.Injective e := by
    intro x y h
    exact (Fintype.equivFin Q).injective (Fin.ext (Nat.cast_injective h))
  let x := fun i => e (p i).1
  let y := fun i => e (p i).2
  let v : I → Fin (k+2) × Fin (k+2) → ℚ :=
    fun i a => x i ^ a.1.val * y i ^ a.2.val
  have li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    by_contra hn
    obtain ⟨i, hi, hmax⟩ := exists_max_image (univ.filter fun i => c i ≠ 0) d
      ⟨i₀, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    obtain ⟨A, hA, hx, hy, hsep⟩ := hw i
    let B := univ \ A
    have hB : #B ≤ k := by
      rw [show B = univ \ A from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
      omega
    let g := fun j => ∏ t ∈ B, ((x j - e t) * (y j - e t))
    have van : ∀ a b : ℕ, a ≤ k+1 → b ≤ k+1 →
        ∑ j, c j * (x j ^ a * y j ^ b) = 0 := by
      intro a b ha hb
      have hh := congrFun hc (⟨a, by omega⟩, ⟨b, by omega⟩)
      simpa only [sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.zero_apply] using hh
    have hh := annihilate x y c e B (k+1) van
    have h1 := hh 1 0 (by omega) (by omega)
    have h0 := hh 0 0 (by omega) (by omega)
    have total : ∑ j, c j * (x j - y i) * g j = 0 := by
      trans (∑ j, c j * (x j ^ 1 * y j ^ 0) * g j) -
        y i * ∑ j, c j * (x j ^ 0 * y j ^ 0) * g j
      swap
      · unfold g
        rw [h1, h0, mul_zero, sub_zero]
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold g
      ring
    have hxy : x i ≠ y i := fun z => hne i (he z)
    rw [sum_eq_single i] at total
    · apply (mul_ne_zero (mul_ne_zero (mem_filter.mp hi).2 (sub_ne_zero.mpr hxy)) _ total)
      apply prod_ne_zero_iff.mpr
      intro t ht
      have h := (mem_sdiff.mp ht).2
      exact mul_ne_zero (sub_ne_zero.mpr (fun z => h (he z ▸ hx)))
        (sub_ne_zero.mpr (fun z => h (he z ▸ hy)))
    · intro j _ hj
      by_cases hz : c j = 0
      · simp [hz]
      have nd := hmax j (mem_filter.mpr ⟨mem_univ _, hz⟩)
      unfold g
      by_cases h : (p j).1 ∈ A
      · by_cases h' : (p j).2 ∈ A
        · rcases hsep j nd h h' with r | r
          · exact (hj (hinj r)).elim
          · simp [x, r, y]
        rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _, h'⟩ : (p j).2 ∈ B)
          (by simp [y]), mul_zero]
      rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _, h⟩ : (p j).1 ∈ B)
        (by simp [x]), mul_zero]
    · simp
  simpa [Module.finrank_pi, sq] using li.fintype_card_le_finrank

end Interpolation

/-! Ordered-pair bookkeeping. -/
private def rect (R : Q → Q → Prop) (A B : Finset Q) :=
  (A ×ˢ B).filter fun z => R z.1 z.2

private def nbr (R : Q → Q → Prop) (A : Finset Q) (v : Q) :=
  A.filter (R v)

omit [Fintype Q] in
private lemma rows (R : Q → Q → Prop) (A B : Finset Q) :
    #(rect R A B) = ∑ x ∈ A, #(nbr R B x) := by
  simp only [rect, nbr, card_filter, sum_product]

omit [Fintype Q] in
private lemma transpose (R : Q → Q → Prop) (sym : ∀ x y, R x y ↔ R y x)
    (A B : Finset Q) : #(rect R A B) = #(rect R B A) := by
  rw [rows, rows]
  simp only [nbr, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (sym y x) rfl rfl

private lemma splitRows (R : Q → Q → Prop) (A B : Finset Q) :
    #(rect R (univ \ A) B) + #(rect R A B) = #(rect R univ B) := by
  rw [rows, rows, rows, sum_sdiff (subset_univ _)]

private lemma budget (R : Q → Q → Prop) (sym : ∀ x y, R x y ↔ R y x)
    (F : Finset Q) (a b c d t : ℕ)
    (hf : ∀ v, t * #(nbr R F v) + a ≤ b)
    (ho : ∀ v, t * (#(nbr R univ v) + #(nbr R F v)) + c ≤ d) :
    t * #(rect R univ univ) + #F * a + #(univ \ F) * c ≤ #F * b + #(univ \ F) * d := by
  have eq : #(rect R univ univ) = #(rect R F F) +
      (#(rect R (univ \ F) univ) + #(rect R (univ \ F) F)) := by
    have e := splitRows R F univ
    rw [transpose R sym F univ, ← splitRows R F F] at e
    omega
  have i := sum_le_sum (s := F) (fun x _ => hf x)
  have j := sum_le_sum (s := univ \ F) (fun x _ => ho x)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at i j
  rw [eq, rows, rows, rows, mul_add t]
  omega

omit [Fintype Q] in
private lemma offdiag (B : Finset Q) :
    #(rect (· ≠ ·) B B) + #B = #B ^ 2 := by
  rw [rows]
  calc
    _ = ∑ x ∈ B, (#(nbr (· ≠ ·) B x) + 1) := by simp [sum_add_distrib]
    _ = ∑ _x ∈ B, #B := by
      apply sum_congr rfl
      intro x hx
      have e : nbr (· ≠ ·) B x = B.erase x := by ext; simp [nbr, ne_comm, and_comm]
      rw [e, card_erase_add_one hx]
    _ = _ := by simp [sq]

-- Delete pairs inside S, then append all ordered pairs on S minus a fixed core.
private lemma subtractPairs (P : Finset (Q × Q)) (S : Finset Q) (l : ℕ)
    (hl : 2 ≤ l) (hr : l ≤ #S) (d : Q × Q → ℕ)
    (hp : ∀ p ∈ P, p.1 ≠ p.2)
    (hw : ∀ p ∈ P, ∃ A : Finset Q, l ≤ #A ∧ p.1 ∈ A ∧ p.2 ∈ A ∧
      ∀ q ∈ P, d q ≤ d p → q.1 ∈ A → q.2 ∈ A → q = p ∨ q = p.swap)
    (s : ℕ) (hs : ∀ p ∈ P, d p ≤ s) :
    #(P \ (S ×ˢ S)) + (#S - l)^2 ≤ (Fintype.card Q - l + 2)^2 := by
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq (show l-2 ≤ #S by omega)
  let B := S \ C
  let U := rect (· ≠ ·) B B
  let V := P \ (S ×ˢ S)
  have hu : ∀ p ∈ U, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 := by
    simp [U, rect, and_assoc]
  have sub : ∀ p ∈ U, p ∈ S ×ˢ S := fun p h =>
    mem_product.mpr ⟨(mem_sdiff.mp (hu p h).1).1, (mem_sdiff.mp (hu p h).2.1).1⟩
  have dis : Disjoint V U :=
    disjoint_left.mpr fun p h h' => (mem_sdiff.mp h).2 (sub p h')
  let D := fun p => if p ∈ U then s+1 else d p
  have cnt : Fintype.card ↥(V ∪ U) ≤ (Fintype.card Q - l + 2)^2 := by
    apply frankl (fun p => p.val) (fun p => D p.val) _ Subtype.val_injective
    · rintro ⟨p,h⟩
      rcases mem_union.mp h with h | h
      · exact hp p (mem_sdiff.mp h).1
      · exact (hu p h).2.2
    rintro ⟨p,h⟩
    change ∃ A : Finset Q, _ ∧ p.1 ∈ A ∧ p.2 ∈ A ∧ _
    rcases mem_union.mp h with h | h
    · obtain ⟨m, o⟩ := mem_sdiff.mp h
      obtain ⟨A, hA, hx, hy, ha⟩ := hw p m
      refine ⟨A, by omega, hx, hy, ?_⟩
      rintro ⟨q,hq⟩ hd
      change D q ≤ D p at hd
      have np : p ∉ U := fun z => o (sub p z)
      have nq : q ∉ U := by
        intro z
        simp only [D, ite_eq_left z, ite_eq_right np] at hd
        have := hs p m
        omega
      exact ha q (mem_sdiff.mp ((mem_union.mp hq).resolve_right nq)).1
        (by simpa only [D, ite_eq_right np, ite_eq_right nq] using hd)
    · obtain ⟨hx, hy, hn⟩ := hu p h
      let A := insert p.1 (insert p.2 C)
      have ca : #A = l := by
        have z : p.1 ∉ insert p.2 C := by simp [hn, (mem_sdiff.mp hx).2]
        unfold A
        rw [card_insert_of_notMem z, card_insert_of_notMem (mem_sdiff.mp hy).2]
        omega
      have sa : A ⊆ S := insert_subset (mem_sdiff.mp hx).1
        (insert_subset (mem_sdiff.mp hy).1 hC)
      refine ⟨A, by omega, by simp [A], by simp [A], ?_⟩
      rintro ⟨q,hq⟩ _ h1 h2
      have mq : q ∈ U := (mem_union.mp hq).resolve_left fun z =>
        (mem_sdiff.mp z).2 (mem_product.mpr ⟨sa h1, sa h2⟩)
      obtain ⟨u,v,w⟩ := hu q mq
      have a := (mem_sdiff.mp u).2
      have b := (mem_sdiff.mp v).2
      change q.1 ∈ A at h1
      change q.2 ∈ A at h2
      change q = p ∨ q = p.swap
      simp only [A, mem_insert, a, b, or_false] at h1 h2
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2
      · exact (w (h1.trans h2.symm)).elim
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
      · exact (w (h1.trans h2.symm)).elim
  rw [Fintype.card_coe, card_union_of_disjoint dis] at cnt
  have eq : #B = #S - l + 2 := by
    unfold B
    rw [card_sdiff_of_subset hC]
    omega
  have ub : #U + #B = #B ^ 2 := offdiag B
  change #V + _ ≤ _
  rw [eq] at ub
  have hsq : (#S-l)^2 ≤ #U := by nlinarith
  omega

/-! Automata, words, distances. -/

variable (δ : Q → α → Q)

/-- Read a word from left to right. -/
def act (w : List α) (x : Q) := w.foldl δ x

omit [Fintype Q] in
@[simp] theorem act_append (u v : List α) (x : Q) :
    act δ (u ++ v) x = act δ v (act δ u x) := List.foldl_append

def Sync : Prop := ∃ w : List α, ∃ t, ∀ x, act δ w x = t

def Merges (k : ℕ) (w : List α) : Prop :=
  ∃ A : Finset Q, #A = k ∧ ∃ t, ∀ x ∈ A, act δ w x = t

private def time {β : Type*} (P : List β → Prop) : ℕ :=
  if h : ∃ n, ∃ w, P w ∧ List.length w = n then Nat.find h else 0

def T (k : ℕ) := time (Merges δ k)

private lemma realizes {β : Type*} {P : List β → Prop} (h : ∃ w, P w) :
    ∃ w, P w ∧ List.length w = time P := by
  obtain ⟨w, hw⟩ := h
  have hh : ∃ n, ∃ v, P v ∧ List.length v = n := ⟨_, w, hw, rfl⟩
  unfold time
  rw [dite_eq_left hh]
  exact Nat.find_spec hh

private lemma cost {β : Type*} {P : List β → Prop} {w : List β} (h : P w) :
    time P ≤ List.length w := by
  unfold time
  split
  · exact Nat.find_min' _ ⟨w,h,rfl⟩
  · exact Nat.zero_le _

private lemma attain (hs : Sync δ) {k : ℕ} (hk : k ≤ Fintype.card Q) :
    ∃ w, Merges δ k w ∧ w.length = T δ k := by
  apply realizes
  obtain ⟨w,t,h⟩ := hs
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (show k ≤ #(univ : Finset Q) by simpa)
  exact ⟨w,A,ha,t,fun x _ => h x⟩

private def dist (x y : Q) := time (fun w => act δ w x = act δ w y)

omit [Fintype Q] in
private lemma dist_sym (x y : Q) : dist δ x y = dist δ y x := by
  unfold dist
  congr 1
  funext w
  exact propext eq_comm

omit [Fintype Q] in
private lemma pairWord (hs : Sync δ) (x y : Q) :
    ∃ w, act δ w x = act δ w y ∧ w.length = dist δ x y := by
  apply realizes
  obtain ⟨w,t,h⟩ := hs
  exact ⟨w, (h x).trans (h y).symm⟩

private def graph (s : ℕ) (x y : Q) : Prop := x ≠ y ∧ dist δ x y ≤ s

omit [Fintype Q] in
private lemma graphSym (s : ℕ) (x y : Q) : graph δ s x y ↔ graph δ s y x := by
  unfold graph
  rw [dist_sym δ x y, ne_comm]

private def compress (A : Finset Q) (w : List α) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ act δ w x = act δ w y

private lemma path (hs : Sync δ) (A : Finset Q) (ha : 2 ≤ #A)
    (s : ℕ) (low : ∀ w, compress δ A w → s ≤ w.length) :
    ∃ P : Finset (Q × Q), #P = 2*s ∧ P ⊆ rect (graph δ s) univ univ ∧
      ∀ p ∈ P, ∃ B : Finset Q, #A ≤ #B ∧ p.1 ∈ B ∧ p.2 ∈ B ∧
        ∀ q ∈ P, dist δ q.1 q.2 ≤ dist δ p.1 p.2 →
          q.1 ∈ B → q.2 ∈ B → q = p ∨ q = p.swap := by
  have hc : ∃ w, compress δ A w := by
    obtain ⟨w,t,h⟩ := hs
    obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp ha
    exact ⟨w,x,hx,y,hy,hn,(h x).trans (h y).symm⟩
  obtain ⟨w,hw,hm⟩ := realizes hc
  have hs' := low w hw
  obtain ⟨x,hx,y,hy,hn,he⟩ := hw
  have level : ∀ i, 0 < i → i ≤ s → ∃ p : Q × Q, p.1 ≠ p.2 ∧ dist δ p.1 p.2 = i ∧
      ∃ B : Finset Q, #A ≤ #B ∧ p.1 ∈ B ∧ p.2 ∈ B ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → i ≤ dist δ u v := by
    intro i hi his
    let a := w.take (w.length-i)
    let b := w.drop (w.length-i)
    have al : a.length = w.length-i := by simp [a]
    have bl : b.length = i := by simp [b]; omega
    have ab : a ++ b = w := List.take_append_drop _ _
    have inj : Set.InjOn (act δ a) ↑A := by
      intro c hc d hd eq
      by_contra hne
      have := cost (P := compress δ A) (w := a) ⟨c,hc,d,hd,hne,eq⟩
      omega
    let B := A.image (act δ a)
    have lb : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → i ≤ dist δ u v := by
      intro u hu v hv hne
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
      obtain ⟨z,hz,hzl⟩ := pairWord δ hs (act δ a c) (act δ a d)
      have := cost (P := compress δ A) (w := a ++ z)
        ⟨c,hc,d,hd,fun h => hne (congrArg _ h), by simpa using hz⟩
      rw [List.length_append] at this
      omega
    have neq : act δ a x ≠ act δ a y := fun h => hn (inj hx hy h)
    have mx := mem_image_of_mem (act δ a) hx
    have my := mem_image_of_mem (act δ a) hy
    refine ⟨(act δ a x, act δ a y), neq, le_antisymm ?_ (lb _ mx _ my neq),
      B, (card_image_iff.mpr inj).ge, mx, my, lb⟩
    rw [← bl]
    exact cost (P := fun z => act δ z (act δ a x) = act δ z (act δ a y))
      (by rw [← act_append, ← act_append, ab, he])
  -- Add a pair and its reversal at each successive distance.
  clear hs'
  induction s with
  | zero => exact ⟨∅,by simp,empty_subset _,by simp⟩
  | succ s ih =>
    obtain ⟨P,cp,sp,wp⟩ := ih (fun w h => Nat.le_of_succ_le (low w h))
      (fun i hi his => level i hi (by omega))
    obtain ⟨p,hp,dp,B,cb,hx,hy,hB⟩ := level (s+1) (by omega) le_rfl
    have ds : dist δ p.swap.1 p.swap.2 = s+1 := (dist_sym δ _ _).trans dp
    have prev : ∀ q ∈ P, graph δ s q.1 q.2 := fun q h => (mem_filter.mp (sp h)).2
    have np : p ∉ P := fun h => by have := (prev p h).2; omega
    have ns : p.swap ∉ P := fun h => by have := (prev p.swap h).2; omega
    have ne : p ≠ p.swap := fun h => hp (congrArg Prod.fst h)
    refine ⟨insert p (insert p.swap P), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [ne,np]), card_insert_of_notMem ns, cp]
      omega
    · intro q hq
      apply mem_filter.mpr
      refine ⟨by simp, ?_⟩
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hp,dp.le⟩
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hp.symm,ds.le⟩
      exact ⟨(prev q hq).1, Nat.le_succ_of_le (prev q hq).2⟩
    intro r hr
    have new : ∀ q ∈ insert p (insert p.swap P), q.1 ∈ B → q.2 ∈ B →
        q = p ∨ q = p.swap := by
      intro q hq u v
      simp only [mem_insert] at hq
      rcases hq with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      have := hB _ u _ v (prev q h).1
      have := (prev q h).2
      omega
    simp only [mem_insert] at hr
    rcases hr with rfl | h | h
    · exact ⟨B,cb,hx,hy,fun q h _ => new q h⟩
    · subst r
      exact ⟨B,cb,hy,hx,fun q h _ u v => (new q h u v).symm⟩
    obtain ⟨C,cC,c1,c2,cc⟩ := wp r h
    refine ⟨C,cC,c1,c2,fun q hq hle => cc q ?_ hle⟩
    have := (prev r h).2
    simp only [mem_insert] at hq
    rcases hq with rfl|e|z
    · omega
    · subst q; omega
    · exact z

private lemma pairCount (hs : Sync δ) {s : ℕ} (u v : Q) (h : s < dist δ u v) :
    2*s ≤ #(rect (graph δ s) univ univ) := by
  have ne : u ≠ v := by
    rintro rfl
    have := cost (P := fun w => act δ w u = act δ w u) (w := []) rfl
    change dist δ u u ≤ 0 at this
    omega
  have lb : ∀ w, compress δ {u,v} w → s ≤ w.length := by
    rintro w ⟨x,hx,y,hy,hn,he⟩
    apply h.le.trans
    apply cost (P := fun z => act δ z u = act δ z v)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with h'|h' <;> subst y <;> first | exact he | exact he.symm | exact (hn rfl).elim
  obtain ⟨P,cp,sp,_⟩ := path δ hs {u,v} (by simp [ne]) s lb
  rw [← cp]; exact card_le_card sp

private lemma compression (hs : Sync δ) (A S : Finset Q) (ha : 2 ≤ #A)
    (hr : #A ≤ #S) (s : ℕ) (low : ∀ w, compress δ A w → s ≤ w.length) :
    2*s + (#S - #A)^2 ≤ (Fintype.card Q - #A + 2)^2 +
      #(rect (graph δ s) S S) := by
  obtain ⟨P,cp,sp,wp⟩ := path δ hs A ha s low
  have h := subtractPairs P S #A ha hr (fun p => dist δ p.1 p.2)
    (fun p h => (mem_filter.mp (sp h)).2.1) wp s (fun p h => (mem_filter.mp (sp h)).2.2)
  have he : P ∩ (S ×ˢ S) ⊆ rect (graph δ s) S S := by
    intro x hx
    obtain ⟨u,v⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨v,(mem_filter.mp (sp u)).2⟩
  have := card_le_card he
  have := card_sdiff_add_card_inter P (S ×ˢ S)
  omega

private lemma ordinary (hs : Sync δ) (A : Finset Q) (ha : 2 ≤ #A)
    (s : ℕ) (low : ∀ w, compress δ A w → s ≤ w.length) :
    2*s ≤ (Fintype.card Q - #A + 2)^2 := by
  obtain ⟨P,cp,sp,wp⟩ := path δ hs A ha s low
  have h := frankl (I := ↥P) (fun p => p.val) (fun p => dist δ p.val.1 p.val.2)
    (Fintype.card Q - #A) Subtype.val_injective
    (fun p => (mem_filter.mp (sp p.property)).2.1) (by
      intro p
      obtain ⟨B,hB,hx,hy,h⟩ := wp p p.property
      exact ⟨B,by omega,hx,hy,fun q => h q q.property⟩)
  rwa [Fintype.card_coe,cp] at h

/-! Defects and singleton inputs. -/
private def fib (f : Q → Q) (v : Q) := univ.filter fun x => f x = v
private def im (f : Q → Q) := univ.image f
private def defect (f : Q → Q) := Fintype.card Q - #(im f)
private def heavy (f : Q → Q) := (im f).filter fun v => 2 ≤ #(fib f v)
private def singles (f : Q → Q) (F : Finset Q) :=
  univ.filter fun x => f x ∈ F ∧ #(fib f (f x)) = 1

private lemma accounting (f : Q → Q) :
    defect f + #(im f) = Fintype.card Q ∧
    #(univ \ im f) = defect f := by
  exact ⟨Nat.sub_add_cancel (card_le_univ _), by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]; rfl⟩

private lemma atLeast (f : Q → Q) {v : Q} (h : v ∈ im f) : 1 ≤ #(fib f v) := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp h
  exact card_pos.mpr ⟨x,by simp [fib]⟩

private lemma fibreSum (f : Q → Q) (B : Finset Q) :
    ∑ v ∈ B, #(fib f v) = #(univ.filter fun x => f x ∈ B) := by
  symm
  have hh : Set.MapsTo f ↑(univ.filter fun x => f x ∈ B) ↑B :=
    fun x h => (mem_filter.mp h).2
  rw [card_eq_sum_card_fiberwise hh]
  apply sum_congr rfl
  intro v hv
  congr 1
  ext x
  simp [fib]
  exact fun h => h.symm ▸ hv

private lemma counts (f : Q → Q) (b : ℕ) (hb : ∀ v, #(fib f v) ≤ b + 1) :
    #(heavy f) ≤ defect f ∧ defect f ≤ b * #(heavy f) ∧
    Fintype.card Q ≤ #(singles f univ) + (b+1) * #(heavy f) := by
  have hsum : ∑ v ∈ im f, #(fib f v) = Fintype.card Q := by
    rw [fibreSum]
    have eq : (univ.filter fun x => f x ∈ im f) = univ := by
      exact filter_true_of_mem (fun x hx => mem_image_of_mem f hx)
    rw [eq,card_univ]
  have c := (accounting f).1
  have hl := sum_le_sum (s := im f) (f := fun v => 1 + if 2 ≤ #(fib f v) then 1 else 0)
    (g := fun v => #(fib f v)) (by
      intro v hv
      have := atLeast f hv
      split <;> omega)
  have hu := sum_le_sum (s := im f) (f := fun v => #(fib f v))
    (g := fun v => 1 + b * (if 2 ≤ #(fib f v) then 1 else 0)) (by
      intro v _
      have := hb v
      split <;> omega)
  simp only [hsum, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum,
    ← card_filter] at hl hu
  change #(im f) + #(heavy f) ≤ _ at hl
  change _ ≤ #(im f) + b * #(heavy f) at hu
  have h := sum_le_card_nsmul (heavy f) (fun v => #(fib f v)) (b+1) (fun v _ => hb v)
  rw [fibreSum, smul_eq_mul, mul_comm #(heavy f)] at h
  have cov : univ ⊆ singles f univ ∪ univ.filter fun x => f x ∈ heavy f := by
    intro x hx
    have m : f x ∈ im f := mem_image_of_mem f hx
    have := atLeast f m
    by_cases hz : #(fib f (f x)) = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,mem_univ _,hz⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨m,by omega⟩⟩)
  have hc := (card_le_card cov).trans (card_union_le _ _)
  rw [card_univ] at hc
  omega

private lemma extendLoss (f g : Q → Q) (F : Finset Q) :
    #(singles g F \ im f) ≤ #(F \ im (g ∘ f)) := by
  have uniq : ∀ x ∈ singles g F, ∀ y, g y = g x → y = x := by
    intro x h y hy
    exact card_le_one.mp (mem_filter.mp h).2.2.le
      y (mem_filter.mpr ⟨mem_univ _,hy⟩) x (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  apply card_le_card_of_injOn g
  · intro x hx
    obtain ⟨m,o⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨(mem_filter.mp m).2.1, ?_⟩
    intro h
    obtain ⟨y,_,he⟩ := mem_image.mp h
    exact o (mem_image.mpr ⟨y,mem_univ _,uniq x m (f y) he⟩)
  · intro x hx y _ hxy
    exact (uniq x (mem_sdiff.mp hx).1 y hxy.symm).symm

private lemma singleLoss (f g : Q → Q) :
    #(singles g univ \ im f) + defect g ≤ defect (g ∘ f) := by
  have sub : im (g ∘ f) ⊆ im g := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem g (mem_univ _)
  have e : singles g univ = singles g (im g) := by
    ext x
    have m : g x ∈ im g := mem_image_of_mem g (mem_univ _)
    simp [singles,m]
  rw [e]
  have h := extendLoss f g (im g)
  rw [card_sdiff_of_subset sub] at h
  have := card_le_univ (im g)
  have := card_le_card sub
  unfold defect
  omega

private lemma large (w : List α) (t : Q) (k : ℕ) (hk : k ≤ #(fib (act δ w) t)) :
    T δ k ≤ w.length := by
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq hk
  exact cost (P := Merges δ k) ⟨A,hc,t,fun x hx => (mem_filter.mp (hA hx)).2⟩

private lemma ceiling {w : List α} {k : ℕ} (h : w.length < T δ k) (v : Q) :
    #(fib (act δ w) v) < k := lt_of_not_ge (fun z => h.not_ge (large δ w v k z))

private lemma joinFib (w z : List α) {v u : Q} (hne : v ≠ u)
    (he : act δ z v = act δ z u) (k : ℕ)
    (hk : k ≤ #(fib (act δ w) v) + #(fib (act δ w) u)) :
    T δ k ≤ w.length + z.length := by
  let f := act δ w
  have hd : Disjoint (fib f v) (fib f u) := disjoint_left.mpr fun x h h' =>
    hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  rw [← List.length_append]
  apply large δ _ (act δ z u)
  rw [← card_union_of_disjoint hd] at hk
  apply hk.trans
  apply card_le_card
  intro x hx
  apply mem_filter.mpr
  rw [act_append]
  rcases mem_union.mp hx with h|h
  · exact ⟨mem_univ _,(congrArg (act δ z) (mem_filter.mp h).2).trans he⟩
  · exact ⟨mem_univ _,congrArg (act δ z) (mem_filter.mp h).2⟩

private lemma heavyLow (w : List α) (s : ℕ) (h : w.length + s ≤ T δ 4)
    (z : List α) (hz : compress δ (heavy (act δ w)) z) : s ≤ z.length := by
  obtain ⟨x,hx,y,hy,hn,he⟩ := hz
  have := joinFib δ w z hn he 4
    (Nat.add_le_add (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  omega

private lemma holes (hs : Sync δ) (s k : ℕ) (w : List α) (v : Q)
    (hv : k ≤ #(fib (act δ w) v)) (h : w.length + s < T δ (k+1)) (F : Finset Q) :
    nbr (graph δ s) F v ⊆ F \ im (act δ w) := by
  intro u hu
  obtain ⟨mu,ne,le⟩ := mem_filter.mp hu
  refine mem_sdiff.mpr ⟨mu, fun m => ?_⟩
  obtain ⟨z,he,hz⟩ := pairWord δ hs v u
  have := joinFib δ w z ne he (k+1) (Nat.add_le_add hv (atLeast _ m))
  omega

private lemma lost (f g : Q → Q) (F : Finset Q) :
    2 * #(F \ im (g ∘ f)) ≤ defect f + #(singles g F \ im f) + 2 * #(F \ im g) ∧
    defect (g ∘ f) + #(F \ im (g ∘ f)) ≤
      defect f + #(singles g F \ im f) + defect g + #(F \ im g) := by
  let B := im g \ im (g ∘ f)
  let L := B.filter fun y => y ∈ F ∧ #(fib g y) = 1
  have count : #B + #(B ∩ F) ≤ defect f + #(singles g F \ im f) := by
    have h := sum_le_sum (s := B)
      (f := fun y => 1 + if y ∈ F then 1 else 0)
      (g := fun y => #(fib g y) + if y ∈ F ∧ #(fib g y) = 1 then 1 else 0)
      (by
        intro y hy
        have := atLeast g (mem_sdiff.mp hy).1
        split_ifs <;> simp_all only [true_and, not_true_eq_false, false_and] <;> omega)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter,
      filter_mem_eq_inter, fibreSum] at h
    apply h.trans
    apply Nat.add_le_add
    · rw [← (accounting f).2]
      apply card_le_card
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ _, fun m => ?_⟩
      obtain ⟨z,_,rfl⟩ := mem_image.mp m
      exact (mem_sdiff.mp (mem_filter.mp hx).2).2 (mem_image_of_mem _ (mem_univ z))
    · change #L ≤ _
      apply card_le_card_of_surjOn g
      intro y hy
      obtain ⟨m,u,v⟩ := mem_filter.mp hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_sdiff.mp m).1
      refine ⟨x,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,u,v⟩,?_⟩,rfl⟩
      rintro h
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact (mem_sdiff.mp m).2 (mem_image_of_mem _ (mem_univ z))
  have sub : F \ im (g ∘ f) ⊆ (B ∩ F) ∪ (F \ im g) := by
    intro x h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    by_cases h : x ∈ im g
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,n⟩,m⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,h⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  have hi := card_le_card (inter_subset_left : B ∩ F ⊆ B)
  have hb : defect (g ∘ f) ≤ defect g + #B := by
    have a := (accounting (g ∘ f)).1
    have b := (accounting g).1
    have c := card_sdiff_add_card_inter (im g) (im (g ∘ f))
    have d := card_le_card (inter_subset_right : im g ∩ im (g ∘ f) ⊆ im (g ∘ f))
    unfold B
    omega
  omega

omit [Fintype Q] in
private lemma unionCost (A B C : Finset Q) :
    #((A ∪ B) \ C) ≤ #(A \ C) + #(B \ C) := by
  rw [union_sdiff_distrib]
  exact card_union_le _ _

-- Finite closure: at most K doublings of the loss allowance.
private lemma closeSet (m K i e : ℕ) (hk : 0 < K) (C : Finset Q)
    (room : K * Fintype.card Q ≤ K * #C + i * Fintype.card Q)
    (hc : ∀ w : List α, w.length ≤ (i+1)*m → #(C \ im (act δ w)) ≤ e) :
    ∃ F : Finset Q, C ⊆ F ∧ ∀ w : List α, w.length ≤ m →
      #(F \ im (act δ w)) ≤ 2^i * e ∧ K * #(singles (act δ w) F \ F) ≤ Fintype.card Q := by
  induction i generalizing C e with
  | zero =>
    simp only [zero_mul, add_zero] at room
    have h := Nat.le_of_mul_le_mul_left room hk
    refine ⟨C,Subset.rfl,fun w hw => ⟨by simpa using hc w (by simpa), ?_⟩⟩
    have sub : singles (act δ w) C \ C ⊆ univ \ C := sdiff_subset_sdiff (subset_univ _) Subset.rfl
    have le := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.sub_eq_zero_of_le h] at le
    simp [Nat.eq_zero_of_le_zero le]
  | succ i ih =>
    by_cases stop : ∀ w : List α, w.length ≤ m →
        K * #(singles (act δ w) C \ C) ≤ Fintype.card Q
    · refine ⟨C,Subset.rfl,fun w hw => ⟨?_, stop w hw⟩⟩
      exact (hc w (by rw [Nat.succ_mul];omega)).trans
        (Nat.le_mul_of_pos_left e (by exact pow_pos (by decide) _))
    push Not at stop
    obtain ⟨y,hy,big⟩ := stop
    let B := singles (act δ y) C
    have inc : #(C ∪ B) = #C + #(B \ C) := by
      have := card_union_add_card_inter B C
      have := card_sdiff_add_card_inter B C
      rw [union_comm]
      omega
    have more : K * Fintype.card Q ≤ K * #(C ∪ B) + i * Fintype.card Q := by
      rw [inc, mul_add]
      rw [Nat.succ_mul] at room
      unfold B
      omega
    have bound : ∀ w : List α, w.length ≤ (i+1)*m →
        #((C ∪ B) \ im (act δ w)) ≤ 2*e := by
      intro w hw
      apply (unionCost C B _).trans
      have h := extendLoss (act δ w) (act δ y) C
      have he : act δ (w ++ y) = act δ y ∘ act δ w := by ext; simp
      rw [← he] at h
      have hyw := hc (w ++ y) (by rw [List.length_append, Nat.succ_mul (i+1)]; omega)
      have := hc w (by rw [Nat.succ_mul (i+1)]; omega)
      unfold B
      omega
    obtain ⟨F,sub,b⟩ := ih (2*e) (C ∪ B) more bound
    rw [pow_succ,mul_assoc]
    exact ⟨F,Subset.trans subset_union_left sub,b⟩

private def peak (m : ℕ) :=
  Nat.findGreatest (fun r => ∃ w : List α, w.length ≤ m ∧ defect (act δ w) = r)
    (Fintype.card Q)

private lemma peakWord (m : ℕ) :
    ∃ w : List α, w.length ≤ m ∧ defect (act δ w) = peak δ m :=
  Nat.findGreatest_spec (P := fun r => ∃ w : List α, w.length ≤ m ∧ defect (act δ w) = r)
    (show defect (act δ []) ≤ Fintype.card Q from Nat.sub_le _ _) ⟨[],Nat.zero_le _,rfl⟩

private lemma below (m : ℕ) {w : List α} (hw : w.length ≤ m) :
    defect (act δ w) ≤ peak δ m := by
  by_contra! h
  exact Nat.findGreatest_is_greatest (P := fun r => ∃ z : List α,
    z.length ≤ m ∧ defect (act δ z) = r) h (Nat.sub_le _ _) ⟨w,hw,rfl⟩

private lemma peak_le (m : ℕ) : peak δ m ≤ Fintype.card Q := Nat.findGreatest_le _

private lemma plateau (L K b : ℕ) (hl : 1 ≤ L) (hk : 0 < K) :
    ∃ m, b ≤ m ∧ m ≤ L^K * b ∧ peak δ (L*m) ≤ peak δ m + Fintype.card Q / K := by
  by_contra! bad
  have grow : ∀ i ≤ K, i * (Fintype.card Q / K + 1) ≤ peak δ (L^i*b) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h := bad (L^i*b) (Nat.le_mul_of_pos_left b (pow_pos hl _))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl (by omega : i ≤ K)))
      rw [pow_succ', mul_assoc, Nat.succ_mul]
      have := ih (by omega)
      omega
  have := (grow K le_rfl).trans (peak_le δ _)
  exact (Nat.lt_mul_div_succ _ hk).not_ge this

def Strong : Prop := ∀ x y, ∃ w : List α, act δ w x = y

private lemma reach (x y : Q) (h : ∃ w, act δ w x = y) :
    ∃ w, act δ w x = y ∧ w.length < Fintype.card Q := by
  obtain ⟨w,hw,hm⟩ := realizes h
  refine ⟨w,hw,?_⟩
  let f := fun i : ℕ => act δ (w.take i) x
  have strict : ∀ i j, i < j → j ≤ w.length → f i ≠ f j := by
    intro i j ij jl e
    have e' : act δ (w.take i ++ w.drop j) x = y := by
      rw [act_append, show act δ (w.take i) x = act δ (w.take j) x from e,
        ← act_append,List.take_append_drop,hw]
    have c := cost (P := fun z => act δ z x = y) e'
    rw [List.length_append,List.length_take,List.length_drop] at c
    omega
  have inj : Set.InjOn f ↑(range (w.length+1)) := by
    intro i hi j hj e
    have := mem_range.mp hi
    have := mem_range.mp hj
    rcases lt_trichotomy i j with u|u|u
    · exact (strict i j u (by omega) e).elim
    · exact u
    · exact (strict j i u (by omega) e.symm).elim
  have c := card_le_univ ((range (w.length+1)).image f)
  rwa [card_image_iff.mpr inj,card_range] at c

private lemma appendFib (w z : List α) (x : Q) :
    #(fib (act δ w) x) ≤ #(fib (act δ (w ++ z)) (act δ z x)) := by
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _, by rw [act_append,(mem_filter.mp hu).2]⟩

private lemma route (hs : Sync δ) (sc : Strong δ) (k l : ℕ) (h : T δ k ≤ l)
    (hk : k ≤ Fintype.card Q) (v : Q) :
    ∃ w : List α, w.length < l + Fintype.card Q ∧ k ≤ #(fib (act δ w) v) := by
  obtain ⟨u,⟨A,ca,t,ht⟩,hu⟩ := attain δ hs hk
  obtain ⟨z,hz,hl⟩ := reach δ t v (sc t v)
  refine ⟨u ++ z,by rw [List.length_append];omega,?_⟩
  rw [← hz, ← ca]
  exact (card_le_card (show A ⊆ fib (act δ u) t from fun x hx =>
    mem_filter.mpr ⟨mem_univ _,ht x hx⟩)).trans (appendFib δ u z t)

private lemma double (hs : Sync δ) (hn : 2 ≤ Fintype.card Q) : T δ 2 ≤ 1 := by
  obtain ⟨P,cp,sp,_⟩ := path δ hs univ (by simpa) 1 (by
    rintro (_|⟨a,w⟩) ⟨x,_,y,_,hne,he⟩
    · exact (hne he).elim
    · simp)
  obtain ⟨⟨x,y⟩,h⟩ := card_pos.mp (show 0 < #P by omega)
  have he : graph δ 1 x y := (mem_filter.mp (sp h)).2
  obtain ⟨w,hw,hl⟩ := pairWord δ hs x y
  apply le_trans _ (hl.le.trans he.2)
  apply large δ w (act δ w y)
  exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hw⟩,
    y,mem_filter.mpr ⟨mem_univ _,rfl⟩,he.1⟩

private lemma many (hs : Sync δ) (hn : 4 ≤ Fintype.card Q)
    (s k : ℕ) (w : List α) (v : Q)
    (hv : k ≤ #(fib (act δ w) v)) (h : w.length + s < T δ (k+1)) (hk : k+1 ≤ 4) :
    2*s ≤ #(rect (graph δ s) univ univ) := by
  by_contra! bad
  have hall : univ ⊆ fib (act δ w) v := by
    intro x hx
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra ne
    have le : dist δ v (act δ w x) ≤ s :=
      le_of_not_gt (fun z => bad.not_ge (pairCount δ hs v _ z))
    exact (mem_sdiff.mp (holes δ hs s k w v hv h univ
      (mem_filter.mpr ⟨mem_univ _,Ne.symm ne,le⟩ : act δ w x ∈ nbr (graph δ s) univ v))).2
      (mem_image_of_mem _ hx)
  have c := card_le_card hall
  rw [card_univ] at c
  have := large δ w v (k+1) (hk.trans (hn.trans c))
  omega

private lemma imAppend (u v : List α) : im (act δ (u ++ v)) ⊆ im (act δ v) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rw [act_append]
  exact mem_image_of_mem _ (mem_univ _)

private lemma twoPoints (w : List α) (h : w.length < T δ 4) (hn : 4 ≤ Fintype.card Q)
    (v : Q) : ∃ y ∈ im (act δ w), y ≠ v := by
  by_contra! h'
  have sub : univ ⊆ fib (act δ w) v := fun x hx =>
    mem_filter.mpr ⟨hx,h' _ (mem_image_of_mem _ hx)⟩
  have hc := card_le_card sub
  rw [card_univ] at hc
  exact h.not_ge (large δ w v 4 (hn.trans hc))

private lemma bonusArith (n l a s e : ℕ) (hl : a ≤ 2*l) (ha : a+l ≤ n)
    (h : 2*s + (n-a-l)^2 ≤ (n-l+2)^2 + n*e) :
    4*s ≤ n^2 + 2*n*e + 8*(n+1) := by
  have h1 : n-a-l + a + l = n := by omega
  have h2 : n-l = n-a-l + a := by omega
  rw [h2] at h
  have ht := Nat.mul_le_mul_left a hl
  generalize n-a-l = r at *
  nlinarith only [h, ht, congrArg (fun z => z^2) h1, h1,
    Nat.mul_le_mul_left a h1.le, Nat.mul_le_mul_left a h1.ge,
    Nat.zero_le l, sq_nonneg ((n : ℤ)-2*a)]

/-- Quantitative version of the quarter bound. Along strongly connected
sequences with subquadratic T₃, first fix K, then let K grow. -/
theorem quarter (hs : Sync δ) (sc : Strong δ) (hn : 4 ≤ Fintype.card Q)
    (K : ℕ) (hk : 0 < K) :
    4 * T δ 4 ≤ (Fintype.card Q)^2 + 2 * Fintype.card Q * (Fintype.card Q / K) +
      8 * (Fintype.card Q + 1) + 8 * (3^K * (T δ 3 + Fintype.card Q)) := by
  obtain ⟨m,hm,mb,flat⟩ := plateau δ 3 K (T δ 3 + (Fintype.card Q)) (by decide) hk
  by_cases small : T δ 4 ≤ 2*m
  · omega
  obtain ⟨u,hu,du⟩ := peakWord δ m
  let S := im (act δ u)
  let s := T δ 4 - 2*m
  have len : s + 2*m = T δ 4 := by omega
  have atV : ∀ v ∈ S, ∃ w : List α, w.length < 2*m ∧
      3 ≤ #(fib (act δ w) v) ∧ im (act δ w) ⊆ S := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz,hf⟩ := route δ hs sc 3 (T δ 3) le_rfl (by omega) x
    exact ⟨z ++ u,by rw [List.length_append];omega,hf.trans (appendFib δ z u x),imAppend δ z u⟩
  have edge : #(rect (graph δ s) S S) ≤ (Fintype.card Q) * ((Fintype.card Q)/K) := by
    rw [rows]
    apply le_trans _ (Nat.mul_le_mul_right _ (show #S ≤ (Fintype.card Q) from card_le_univ _))
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro v hv
    obtain ⟨w,hw,hf,sub⟩ := atV v hv
    apply (card_le_card (holes δ hs s 3 w v hf (by change w.length + s < T δ 4; omega) S)).trans
    rw [card_sdiff_of_subset sub]
    have h := (below δ (3*m) (w := w) (by omega)).trans flat
    have := (accounting (act δ w)).1
    have hn0 := Nat.zero_le (Fintype.card Q / K)
    have hc : defect (act δ u) + #S = (Fintype.card Q) := (accounting _).1
    omega
  let H := heavy (act δ u)
  have lh : defect (act δ u) ≤ 2*#H :=
    (counts _ 2 (fun v => Nat.le_of_lt_succ (ceiling δ (w := u) (k := 4) (by omega) v))).2.1
  have sh : #H ≤ #S := card_filter_le _ _
  have ext : ∃ A : Finset Q, 2 ≤ #A ∧ #H ≤ #A ∧ #A ≤ #S ∧
      ∀ z, compress δ A z → s ≤ z.length := by
    by_cases h : 2 ≤ #H
    · exact ⟨H,h,le_rfl,sh,heavyLow δ u s (by omega)⟩
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
    let v := act δ u x
    have hv : v ∈ S := mem_image_of_mem _ (mem_univ _)
    obtain ⟨w,hw,hf,sub⟩ := atV v hv
    obtain ⟨y,hy,hnv⟩ := twoPoints δ w (by omega) hn v
    have cc : #({y,v} : Finset Q) = 2 := by simp [hnv]
    refine ⟨{y,v},cc.ge,by omega,card_le_card (insert_subset (sub hy) (singleton_subset_iff.mpr hv)),?_⟩
    rintro z ⟨r,hr,t,ht,hne,hz⟩
    have e : act δ z v = act δ z y := by
      simp only [mem_insert,mem_singleton] at hr ht
      rcases hr with rfl|rfl <;> rcases ht with ht|ht <;> subst t <;>
        first | exact hz | exact hz.symm | exact (hne rfl).elim
    have := joinFib δ w z hnv.symm e 4 (Nat.add_le_add hf (atLeast _ hy))
    omega
  obtain ⟨A,hA,hH,hS,low⟩ := ext
  have c := compression δ hs A S hA hS s low
  have hc : defect (act δ u) + #S = (Fintype.card Q) := (accounting _).1
  have h := bonusArith (Fintype.card Q) #A (defect (act δ u)) s ((Fintype.card Q)/K) (by omega) (by omega) (by
    rw [show (Fintype.card Q)-defect (act δ u) = #S by omega]
    exact c.trans (Nat.add_le_add_left edge _))
  omega

/-! Long triple times. All counts below are unnormalized. -/
private structure Control (m a e : ℕ) (F : Finset Q) : Prop where
  size : Fintype.card Q ≤ #F + 2*a
  short : ∀ w : List α, w.length ≤ 2*m →
    defect (act δ w) ≤ a + e ∧ #(F \ im (act δ w)) ≤ e ∧
    #(singles (act δ w) F \ F) ≤ e
  long : ∀ x : List α, x.length + m < T δ 3 →
    #(F \ im (act δ x)) + #(univ \ F) ≤ peak δ (T δ 3 - 1) + a

private lemma prepare (K m : ℕ) (hk : 0 < K) (hm : m < T δ 3)
    (flat : peak δ ((2*(K+1)+1)*m) ≤ peak δ m + Fintype.card Q / (K*2^K)) :
    ∃ F, Control δ m (peak δ m) (Fintype.card Q / K) F := by
  obtain ⟨u,hu,du⟩ := peakWord δ m
  let C := singles (act δ u) univ
  have hc : Fintype.card Q ≤ #C + 2*peak δ m := by
    obtain ⟨h,_,c⟩ := counts (act δ u) 1
      (fun v => Nat.le_of_lt_succ (ceiling δ (w := u) (k := 3) (by omega) v))
    unfold C
    omega
  have he : 2^K * (Fintype.card Q / (K*2^K)) ≤ Fintype.card Q / K := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [mul_comm _ K, ← mul_assoc]
    exact Nat.mul_div_le _ _
  have small := (Nat.le_mul_of_pos_left (Fintype.card Q / (K*2^K))
    (show 0 < 2^K from pow_pos (by decide) _)).trans he
  rw [Nat.succ_mul, mul_comm 2 (K+1), mul_assoc] at flat
  have first : ∀ w : List α, w.length ≤ (K+1)*(2*m) →
      #(C \ im (act δ w)) ≤ Fintype.card Q / (K*2^K) := by
    intro w hw
    have h := singleLoss (act δ w) (act δ u)
    have eq : act δ u ∘ act δ w = act δ (w ++ u) := by ext; simp
    rw [eq,du] at h
    have := (below δ _ (w := w ++ u) (by rw [List.length_append]; omega)).trans flat
    unfold C
    omega
  obtain ⟨F,sub,b⟩ := closeSet δ (2*m) K K _ hk C (by omega) first
  have cs := card_le_card sub
  refine ⟨F,by omega,?_,?_⟩
  · intro w hw
    obtain ⟨f,s⟩ := b w hw
    have h := (below δ _ (w := w) (by rw [Nat.succ_mul];omega)).trans flat
    exact ⟨by omega,f.trans he,(Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])⟩
  · intro x hx
    have h := singleLoss (act δ x) (act δ u)
    have eq : act δ u ∘ act δ x = act δ (x ++ u) := by ext; simp
    rw [eq,du] at h
    have := below δ (T δ 3 - 1) (w := x ++ u) (by rw [List.length_append];omega)
    have su : F \ im (act δ x) ⊆ (C \ im (act δ x)) ∪ (F \ C) := by
      intro v hv
      obtain ⟨m,o⟩ := mem_sdiff.mp hv
      by_cases z : v ∈ C
      · exact mem_union_left _ (mem_sdiff.mpr ⟨z,o⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨m,z⟩)
    have t := (card_le_card su).trans (card_union_le _ _)
    rw [card_sdiff_of_subset sub] at t
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := card_le_univ F
    change #(C \ _) + _ ≤ _ at h
    omega

private lemma tripleBound (hs : Sync δ) (sc : Strong δ) (hn : 4 ≤ Fintype.card Q)
    (m a e : ℕ) (hm : Fintype.card Q ≤ m) (ht : 2*m < T δ 3)
    (F : Finset Q) (hc : Control δ m a e F) :
    2 * T δ 3 ≤ #(univ \ F) * a + 2 * Fintype.card Q * e + 4*m + 2 := by
  let s := T δ 3 - 2*m - 1
  have len : s + 2*m + 1 = T δ 3 := by omega
  have r := route δ hs sc 2 1 (double δ hs (by omega)) (by omega)
  have b : ∀ v, #(nbr (graph δ s) F v) ≤ e ∧ #(nbr (graph δ s) univ v) ≤ a+e := by
    intro v
    obtain ⟨w,hw,hv⟩ := r v
    obtain ⟨q,f,_⟩ := hc.short w (by omega)
    have sub := holes δ hs s 2 w v hv (by change w.length + s < T δ 3; omega)
    exact ⟨(card_le_card (sub F)).trans f,
      (card_le_card (sub univ)).trans ((accounting _).2.le.trans q)⟩
  have c := budget (graph δ s) (graphSym δ s) F 0 e 0 (a+2*e) 1
    (fun v => by have := b v; omega) (fun v => by have := b v; omega)
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  obtain ⟨w,hw,hv⟩ := r v
  have low := many δ hs hn s 2 w v hv (by change w.length + s < T δ 3; omega) (by decide)
  have eq : #(univ \ F) + #F = Fintype.card Q := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.sub_add_cancel (card_le_univ _)]
  linarith only [c,low,len,congrArg (fun z => z*e) eq,Nat.zero_le (#F*e)]

private lemma fourBound (hs : Sync δ) (sc : Strong δ) (hn : 4 ≤ Fintype.card Q)
    (m a e : ℕ) (hm : Fintype.card Q ≤ m) (ht : 2*m < T δ 3)
    (F : Finset Q) (hc : Control δ m a e F)
    (h : ℕ) (hh : peak δ (T δ 3-1) = h) (p : ℕ) (hp : #(univ \ F) = p)
    (hd : T δ 3 + Fintype.card Q ≤ T δ 4) :
    4*(T δ 4 - T δ 3 - Fintype.card Q) + #F*p + p*(2*p) ≤
      #F*(2*h+a+3*e) + p*(4*h+4*a+6*e) := by
  let s := T δ 4 - T δ 3 - Fintype.card Q
  have len : s + T δ 3 + Fintype.card Q = T δ 4 := by omega
  have r : ∀ v, ∃ w : List α, T δ 3 ≤ w.length ∧ w.length < T δ 3 + Fintype.card Q ∧
      3 ≤ #(fib (act δ w) v) := by
    intro v
    obtain ⟨w,hw,hv⟩ := route δ hs sc 3 (T δ 3) le_rfl (by omega) v
    exact ⟨w,large δ w v 3 hv,hw,hv⟩
  have b : ∀ v, 2 * #(nbr (graph δ s) F v) + p ≤ 2*h+a+3*e ∧
      2 * (#(nbr (graph δ s) univ v) + #(nbr (graph δ s) F v)) + 2*p ≤ 4*h+4*a+6*e := by
    intro v
    obtain ⟨w,lw,hw,hv⟩ := r v
    let x := w.take (T δ 3 - m - 1)
    let y := w.drop (T δ 3 - m - 1)
    have lx : x.length + m < T δ 3 := by simp [x];omega
    have ly : y.length ≤ 2*m := by simp [y];omega
    have eq : act δ y ∘ act δ x = act δ w := by ext; simp [← act_append,x,y]
    have q := hc.long x lx
    obtain ⟨dy,my,sy⟩ := hc.short y ly
    have dx := below δ (T δ 3-1) (w := x) (by omega)
    have sub : singles (act δ y) F \ im (act δ x) ⊆
        (F \ im (act δ x)) ∪ (singles (act δ y) F \ F) := by
      intro z hz
      obtain ⟨u,no⟩ := mem_sdiff.mp hz
      by_cases m : z ∈ F
      · exact mem_union_left _ (mem_sdiff.mpr ⟨m,no⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨u,m⟩)
    have cs := (card_le_card sub).trans (card_union_le _ _)
    have L := lost (act δ x) (act δ y) F
    rw [eq] at L
    have z := holes δ hs s 3 w v hv (by change w.length + s < T δ 4; omega)
    have i := card_le_card (z F)
    have j := (card_le_card (z univ)).trans (accounting _).2.le
    omega
  have c := budget (graph δ s) (graphSym δ s) F p (2*h+a+3*e) (2*p) (4*h+4*a+6*e)
    2 (fun v => (b v).1) (fun v => (b v).2)
  rw [hp] at c
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  obtain ⟨w,_,hw,hv⟩ := r v
  have low := many δ hs hn s 3 w v hv (by change w.length + s < T δ 4; omega) (by decide)
  change 4*s + _ + _ ≤ _
  omega

private lemma prefixEstimate (hs : Sync δ) (m : ℕ) (hm : m < T δ 3)
    (h : 2 ≤ peak δ m) :
    2 * (T δ 4 - m) ≤ (Fintype.card Q - peak δ m + 2)^2 := by
  obtain ⟨u,hu,du⟩ := peakWord δ m
  obtain ⟨a,b,_⟩ := counts (act δ u) 1
    (fun v => Nat.le_of_lt_succ (ceiling δ (w := u) (k := 3) (by omega) v))
  have eq : peak δ m = #(heavy (act δ u)) := by omega
  by_cases z : T δ 4 ≤ m
  · rw [Nat.sub_eq_zero_of_le z]; simp
  rw [eq]
  exact ordinary δ hs _ (by omega) _ (heavyLow δ u _ (by omega))

/-! Arithmetic for the long-triple branch. -/
private lemma boundA (n m D a : ℕ) (hn : 10 ≤ n) (hm : n ≤ m)
    (small : 50000 * (m+1) ≤ n^2) (big : 17*n^2 < 60*D)
    (hc : 2 ≤ a → 2 * (D-m) ≤ (n-a+2)^2) :
    1000*a ≤ 248*n := by
  by_contra! h
  have sq := Nat.pow_le_pow_left (show 1000*(n-a) ≤ 752*n by omega) 2
  have := hc (by omega)
  linarith only [sq,this,small,big,hm,Nat.sub_le n a,show D ≤ D-m+m by omega]

private lemma boundT (n m t a p e : ℕ) (small : 50000*(m+1) ≤ n^2)
    (err : 50000*e ≤ n) (ha : 1000*a ≤ 248*n) (hp : p ≤ 2*a)
    (ht : 2*t ≤ p*a + 2*n*e + 4*m + 2) :
    10000*t ≤ 616*n^2 := by
  have sq := Nat.pow_le_pow_left ha 2
  linarith only [sq,Nat.mul_le_mul_right a hp,small,Nat.mul_le_mul_left n err,ht]

private lemma boundH (n m D t h : ℕ) (hn : 10 ≤ n) (hm : n ≤ m)
    (small : 50000 * (m+1) ≤ n^2) (big : 17*n^2 < 60*D) (ht : 10000*t ≤ 616*n^2)
    (hc : 2 ≤ h → 2 * (D-(t-1)) ≤ (n-h+2)^2) :
    1000*h ≤ 335*n := by
  by_contra! b
  have sq := Nat.pow_le_pow_left (show 1000*(n-h) ≤ 665*n by omega) 2
  have := hc (by omega)
  have cut : D ≤ D-(t-1) + t := by omega
  linarith only [sq,this,small,big,ht,hm,Nat.sub_le n h,cut]

private lemma finishCalc (n m t D a p f e h : ℕ)
    (hm : n ≤ m) (small : 50000*(m+1) ≤ n^2)
    (err : 50000*e ≤ n) (ha : 1000*a ≤ 248*n) (hh : 1000*h ≤ 335*n)
    (hf : f + p = n) (ht : 2*t ≤ p*a + 2*n*e + 4*m + 2)
    (hd : 4*(D-t-n) + f*p + p*(2*p) ≤ f*(2*h+a+3*e) + p*(4*h+4*a+6*e)) :
    60*D ≤ 17*n^2 := by
  have b : 4*D + n*p + p^2 ≤
      n*(2*h+a) + p*(2*h+5*a) + 10*n*e + 8*m + 4*n + 4 := by
    have d : D ≤ D-t-n+t+n := by omega
    subst n
    linarith only [hd,ht,d,Nat.zero_le (f*e)]
  have c : 4000*D + 1000*p^2 ≤
      918*n^2 + 910*p*n + 10000*n*e + 8000*m + 4000*n + 4000 := by
    linarith only [b,Nat.mul_le_mul_left n ha,Nat.mul_le_mul_left n hh,
      Nat.mul_le_mul_left p ha,Nat.mul_le_mul_left p hh]
  have sq : 2 * (1000*p) * (455*n) ≤ (1000*p)^2 + (455*n)^2 := by
    nlinarith [sq_nonneg ((1000*p : ℤ)-455*n)]
  linarith only [sq,c,small,hm,Nat.mul_le_mul_left n err,Nat.zero_le (n^2)]

private lemma longTime (hs : Sync δ) (sc : Strong δ) (hn : 10 ≤ Fintype.card Q)
    (K m : ℕ) (hk : 50000 ≤ K) (hm : Fintype.card Q ≤ m) (ht : 2*m < T δ 3)
    (small : 50000 * (m+1) ≤ (Fintype.card Q)^2)
    (flat : peak δ ((2*(K+1)+1)*m) ≤ peak δ m + Fintype.card Q / (K*2^K)) :
    60 * T δ 4 ≤ 17 * (Fintype.card Q)^2 := by
  by_contra! big
  obtain ⟨F,hc⟩ := prepare δ K m (by omega) (by omega) flat
  have sz := hc.size
  have hf : #F + #(univ \ F) = Fintype.card Q := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.add_sub_of_le (card_le_univ _)]
  have err := (Nat.mul_le_mul_right (Fintype.card Q/K) hk).trans (Nat.mul_div_le _ _)
  have hT := tripleBound δ hs sc (by omega) m _ _ hm ht F hc
  have a := boundA _ m _ (peak δ m) hn hm small big (prefixEstimate δ hs m (by omega))
  have t := boundT _ m _ _ _ _ small err a (by omega) hT
  have h := boundH _ m _ _ _ hn hm small big t
    (prefixEstimate δ hs (T δ 3-1) (by omega))
  have d : T δ 3 + Fintype.card Q ≤ T δ 4 := by omega
  have hd := fourBound δ hs sc (by omega) m _ _ hm ht F hc _ rfl _ rfl d
  exact big.not_ge (finishCalc _ _ _ _ _ _ _ _ _ hm small err a h hf hT hd)

private def scale (K : ℕ) := (2*(K+1)+1)^(K*2^K)
private def cutoff (K : ℕ) :=
  50000 * (scale K + 1 + 3^K * (2 * scale K + 1))

private lemma scBound (hs : Sync δ) (sc : Strong δ) (K : ℕ) (hk : 50000 ≤ K)
    (hn : 10 ≤ Fintype.card Q) (hc : cutoff K ≤ Fintype.card Q) :
    60 * T δ 4 ≤ 17 * (Fintype.card Q)^2 := by
  obtain ⟨m,hm,hu,flat⟩ := plateau δ (2*(K+1)+1) (K*2^K) (Fintype.card Q)
    (by omega) (Nat.mul_pos (by omega) (pow_pos (by decide) _))
  change m ≤ scale K * Fintype.card Q at hu
  have large := Nat.mul_le_mul_right (Fintype.card Q) hc
  unfold cutoff at large
  have sm : 50000*(m+1) ≤ (Fintype.card Q)^2 := by
    linarith only [hu,large,hn,Nat.zero_le (3^K * (2 * scale K + 1) * Fintype.card Q)]
  by_cases ht : 2*m < T δ 3
  · exact longTime δ hs sc hn K m hk hm ht sm flat
  have q := quarter δ hs sc (by omega) K (by omega)
  have e := (Nat.mul_le_mul_right (Fintype.card Q/K) hk).trans (Nat.mul_div_le _ _)
  have v : T δ 3 + Fintype.card Q ≤ (2 * scale K + 1) * Fintype.card Q := by
    rw [add_mul,mul_assoc,one_mul]
    omega
  have low : 50000* (3^K * (T δ 3 + Fintype.card Q)) ≤ (Fintype.card Q)^2 := by
    linarith only [large,Nat.mul_le_mul_left (3^K) v,Nat.zero_le (scale K * Fintype.card Q),
      Nat.zero_le (Fintype.card Q)]
  linarith only [sm,hm,low,q,Nat.mul_le_mul_left (Fintype.card Q) e,
    Nat.zero_le ((Fintype.card Q)^2)]

/-! Reset targets and removal of strong connectivity. -/
private def sink (x : Q) : Prop := ∃ w : List α, ∀ y, act δ w y = x

omit [Fintype Q] in
private lemma closed {x : Q} (hx : sink δ x) (w : List α) : sink δ (act δ w x) := by
  obtain ⟨v,hv⟩ := hx
  exact ⟨v ++ w,fun y => by rw [act_append,hv]⟩

private def restr (x : Subtype (sink δ)) (a : α) : Subtype (sink δ) :=
  ⟨δ x.val a,closed δ x.property [a]⟩

omit [Fintype Q] in
private lemma liftAct (w : List α) (x : Subtype (sink δ)) :
    (act (restr δ) w x).val = act δ w x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (restr δ x a)

omit [Fintype Q] in
private lemma sinkStrong : Strong (restr δ) := by
  intro x y
  obtain ⟨w,hw⟩ := y.property
  exact ⟨w,Subtype.ext ((liftAct δ w x).trans (hw _))⟩

omit [Fintype Q] in
private lemma sinkSync (hs : Sync δ) : Sync (restr δ) := by
  obtain ⟨w,t,h⟩ := hs
  exact ⟨w,⟨t,w,h⟩,fun x => Subtype.ext ((liftAct δ w x).trans (h _))⟩

private lemma sinkMono (hs : Sync δ) (k : ℕ) (hk : k ≤ Fintype.card (Subtype (sink δ))) :
    T δ k ≤ T (restr δ) k := by
  obtain ⟨w,⟨A,hA,t,h⟩,hw⟩ := attain (restr δ) (sinkSync δ hs) hk
  rw [← hw]
  apply cost (P := Merges δ k)
  refine ⟨A.image Subtype.val, (card_image_iff.mpr Subtype.val_injective.injOn).trans hA,
    t.val,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (liftAct δ w x).symm.trans (congrArg Subtype.val (h x hx))

private lemma intoSink (hs : Sync δ) (A : Finset Q) :
    ∃ w, List.length w ≤ #A * Fintype.card Q ∧ ∀ x ∈ A, sink δ (act δ w x) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨w,hw,ha⟩ := ih
    obtain ⟨u,t,hu⟩ := hs
    obtain ⟨z,hz,hl⟩ := reach δ (act δ w x) t ⟨u,hu _⟩
    refine ⟨w ++ z,by rw [List.length_append,card_insert_of_notMem hx,Nat.succ_mul];omega,?_⟩
    intro y hy
    rw [act_append]
    rcases mem_insert.mp hy with rfl|h
    · rw [hz]; exact ⟨u,hu⟩
    exact closed δ (ha _ h) z

private lemma resetCost (hs : Sync δ) (t : Q) (A : Finset Q) :
    ∃ w : List α, w.length ≤ #A * (Fintype.card Q + 2)^2 ∧
      ∀ x ∈ A, act δ w x = act δ w t := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨w,hw,ha⟩ := ih
    have comp : ∃ z, List.length z ≤ (Fintype.card Q + 2)^2 ∧
        act δ z (act δ w x) = act δ z (act δ w t) := by
      generalize act δ w x = u
      generalize act δ w t = v
      by_cases h : u = v
      · exact ⟨[],Nat.zero_le _,congrArg _ h⟩
      obtain ⟨z,he,hz⟩ := pairWord δ hs u v
      have low : ∀ a, compress δ {u,v} a → dist δ u v ≤ a.length := by
        rintro a ⟨p,hp,q,hq,hne,e⟩
        apply cost (P := fun b => act δ b u = act δ b v)
        simp only [mem_insert,mem_singleton] at hp hq
        rcases hp with rfl|rfl <;> rcases hq with hq|hq <;> subst q <;>
          first | exact e | exact e.symm | exact (hne rfl).elim
      have := ordinary δ hs {u,v} (by simp [h]) _ low
      have b := Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.sub_le (Fintype.card Q) #({u,v} : Finset Q)) 2) 2
      exact ⟨z,by omega,he⟩
    obtain ⟨z,hz,he⟩ := comp
    refine ⟨w ++ z,by rw [List.length_append,card_insert_of_notMem hx,Nat.succ_mul];omega,?_⟩
    intro y hy
    rw [act_append,act_append]
    rcases mem_insert.mp hy with rfl|h
    · exact he
    exact congrArg _ (ha _ h)


private lemma smallSink (hs : Sync δ) (hn : 4 ≤ Fintype.card Q)
    (m : ℕ) (hm : Fintype.card (Subtype (sink δ)) ≤ m) :
    T δ 4 ≤ 4 * Fintype.card Q + m * (m+2)^2 := by
  obtain ⟨A,_,ca⟩ := exists_subset_card_eq (show 4 ≤ #(univ : Finset Q) by simpa)
  obtain ⟨w,hw,ha⟩ := intoSink δ hs A
  obtain ⟨u,t,hu⟩ := hs
  obtain ⟨z,hz,h⟩ := resetCost (restr δ) (sinkSync δ ⟨u,t,hu⟩) ⟨t,u,hu⟩ univ
  rw [card_univ] at hz
  have b := hz.trans (Nat.mul_le_mul hm (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) 2))
  apply le_trans _ (show (w ++ z).length ≤ _ by rw [List.length_append,← ca];omega)
  apply cost (P := Merges δ 4)
  refine ⟨A,ca,act δ z t,?_⟩
  intro x hx
  have he := congrArg Subtype.val (h ⟨act δ w x, ha x hx⟩ (mem_univ _))
  rw [liftAct,liftAct] at he
  rw [act_append]
  exact he

private lemma mainBound (hs : Sync δ) (K M : ℕ) (hk : 50000 ≤ K)
    (hm : 10 ≤ M) (hc : cutoff K ≤ M)
    (hn : 500 + M*(M+2)^2 ≤ Fintype.card Q) :
    60 * T δ 4 ≤ 17 * (Fintype.card Q)^2 := by
  by_cases b : M ≤ Fintype.card (Subtype (sink δ))
  · have c := scBound (restr δ) (sinkSync δ hs) (sinkStrong δ) K hk
      (hm.trans b) (hc.trans b)
    have h := sinkMono δ hs 4 (by omega)
    exact (Nat.mul_le_mul_left 60 h).trans (c.trans (Nat.mul_le_mul_left 17
      (Nat.pow_le_pow_left (Fintype.card_subtype_le (sink δ)) 2)))
  have h := smallSink δ hs (by omega) M (by omega)
  have size := Nat.mul_le_mul_right (Fintype.card Q) (show 500 ≤ Fintype.card Q by omega)
  linarith only [hn,h,size,Nat.zero_le (Fintype.card Q)]

/-- Eventual uniform bound. Neither strong connectivity nor a bound on the alphabet
is required. The set of four starting states is existential, not prescribed. -/
theorem rendezvous :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ {Q α : Type*} [Fintype Q] (δ : Q → α → Q),
      Sync δ → N ≤ Fintype.card Q →
      ∃ w, Merges δ 4 w ∧ w.length = T δ 4 ∧ 60 * w.length ≤ 17 * (Fintype.card Q)^2 := by
  obtain ⟨K,hk⟩ : ∃ K : ℕ, 50000 ≤ K := ⟨50000,le_rfl⟩
  let M := 10 + cutoff K
  refine ⟨500 + M*(M+2)^2,by omega,?_⟩
  intro Q α _ δ hs hn
  obtain ⟨w,hw,hl⟩ := attain δ hs (k := 4) (by omega)
  exact ⟨w,hw,hl,hl.symm ▸ mainBound δ hs K M hk (by unfold M; omega) (by unfold M; omega) hn⟩

end RendezvousFourState
