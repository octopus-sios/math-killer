import Conjectures.SolusStableHypersimplex.Resolvent
import Mathlib.Data.Fintype.Pi

/-! Interpretation of the transfer powers as pairs of increasing lists.
Lists are represented by functions on ℕ with zero padding. -/

noncomputable section
namespace SolusStableHypersimplex.Transfer

open PowerSeries Finset
open scoped Classical
variable {d k m : ℕ} {s : Bool} {i j : Site d}

def δ (s : Bool) : ℕ := if s then 1 else 0

def inside (s : Bool) (i : Site d) := δ s ≤ i.val ∧ i.val + δ s ≤ d

def Gap (s : Bool) (m : ℕ) (i j : Site d) : Prop :=
  inside s i ∧ ∃ a b : ℕ, δ s ≤ a ∧ δ s ≤ b ∧ a+b=m ∧ i.val+b=j.val+a

theorem step (s : Bool) (m : ℕ) (i j : Site d) :
    coeff m (T d s) i j = if Gap s m i j then 1 else 0 := by
  have eq (a : ℕ) :
      (∃ x y : ℕ, a ≤ x ∧ a ≤ y ∧ x+y=m ∧ i.val+y=j.val+x) ↔
       2*a ≤ m ∧ fits (m-2*a) i j := by
    unfold fits
    constructor
    · rintro ⟨x,y,h⟩; omega
    · intro h
      exact ⟨(m+i.val-j.val)/2,(m+j.val-i.val)/2,by omega⟩
  simp only [Gap,inside,eq]
  cases s
  · simp only [T,W,δ,Bool.false_eq_true,ite_false,one_mul,entry]
    simp only [fits]; split_ifs <;> omega
  · rcases m with _|_|m <;>
      simp only [T,W,δ,ite_true,Z,mul_assoc,coeff_zero_X_mul,coeff_succ_X_mul,
        Matrix.zero_apply,coeff_C_mul,E_mul,inner,entry,fits] <;> split_ifs <;> omega

abbrev Seq := ℕ → ℕ
abbrev Pair := Seq × Seq

def box (l b : ℕ) : Finset Seq :=
  univ.image fun f : Fin l → Fin (b+1) => fun a => if h : a<l then (f ⟨a,h⟩).val else 0

theorem mem_box {l b : ℕ} {x : Seq} (hx : ∀ a < l, x a ≤ b) (hz : ∀ a, l ≤ a → x a = 0) :
    x ∈ box l b := by
  apply mem_image.mpr
  refine ⟨fun i => ⟨x i, Nat.lt_succ_of_le (hx _ i.isLt)⟩,mem_univ _,?_⟩
  funext a
  split
  · rfl
  · exact (hz _ (by omega)).symm

def rising (s : Bool) (k : ℕ) (x : Seq) : Prop :=
  ∀ a < k, x a + δ s ≤ x (a+1)

theorem mono {x : Seq} (h : rising s k x) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    x a ≤ x b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => have := h b (by omega); specialize ih (by omega); omega

structure Chain (s : Bool) (k m : ℕ) (i j : Site d) (p : Pair) : Prop where
  start : p.1 0 = 0 ∧ p.2 0 = 0
  stop : p.1 k + p.2 k = m ∧ i.val + p.2 k = j.val + p.1 k
  pad : ∀ a, k < a → p.1 a = 0 ∧ p.2 a = 0
  left : rising s k p.1
  right : rising s k p.2
  band : ∀ a < k, p.1 a + δ s ≤ i.val + p.2 a ∧
                    i.val + p.2 a + δ s ≤ p.1 a + d

def chains (s : Bool) (k m : ℕ) (i j : Site d) : Finset Pair :=
  ((box (k+1) m) ×ˢ (box (k+1) m)).filter (Chain s k m i j)

theorem mem_chains {p : Pair} : p ∈ chains s k m i j ↔ Chain s k m i j p := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,h⟩⟩
  · exact mem_box (fun a ha => (mono h.left (Nat.le_of_lt_succ ha) le_rfl).trans
      (by have := h.stop; omega)) (fun a ha => (h.pad a ha).1)
  · exact mem_box (fun a ha => (mono h.right (Nat.le_of_lt_succ ha) le_rfl).trans
      (by have := h.stop; omega)) (fun a ha => (h.pad a ha).2)

def idx (d a : ℕ) : Site d := ⟨min a d,by omega⟩

theorem idx_eq (a b : ℕ) (h : b ≤ a) (h' : a ≤ b+d) (i : Site d) :
    idx d (a-b) = i ↔ a=b+i.val := by
  simp only [idx,Fin.ext_iff]; omega

private def prev (i : Site d) (k m : ℕ) (p : Pair) : (ℕ × ℕ) × Site d :=
  ((p.1 k + p.2 k, m - (p.1 k + p.2 k)),idx d (i.val+p.2 k-p.1 k))

private def cut (k : ℕ) (p : Pair) : Pair :=
  (fun a => if a ≤ k then p.1 a else 0,fun a => if a ≤ k then p.2 a else 0)

private theorem before {p : Pair} (h : Chain s (k+1) m i j p) {u v : ℕ}
    {l : Site d} (e : prev i k m p = ((u,v),l)) :
    cut k p ∈ chains s k u i l ∧ Gap s v l j := by
  have a := h.left k (by omega)
  have b := h.right k (by omega)
  have c := h.band k (by omega)
  have f := h.stop
  simp only [prev,Prod.mk.injEq,idx_eq (i.val+p.2 k) (p.1 k) (by omega) (by omega) l] at e
  constructor
  · rw [mem_chains]
    constructor
    · simpa [cut] using h.start
    · simp [cut]; omega
    · intro t ht; simp [cut,not_le.mpr ht]
    · intro t ht; simpa [cut, Nat.le_of_lt ht, Nat.le_of_lt_succ (Nat.succ_lt_succ ht)] using h.left t (by omega)
    · intro t ht; simpa [cut, Nat.le_of_lt ht, Nat.le_of_lt_succ (Nat.succ_lt_succ ht)] using h.right t (by omega)
    · intro t ht; simpa [cut, Nat.le_of_lt ht] using h.band t (by omega)
  · exact ⟨by unfold inside; omega, p.1 (k+1) - p.1 k,p.2 (k+1) - p.2 k,by omega⟩

private theorem fiber (s : Bool) (k m u v : ℕ) (i j l : Site d) (uv : u+v=m) :
    (↑((chains s (k+1) m i j).filter (fun p => prev i k m p = ((u,v),l))).card : ℤ)
    = (chains s k u i l).card * coeff v (T d s) l j := by
  rw [step]
  split
  next ok =>
    rw [mul_one]
    congr 1
    apply card_bij (fun p _ => cut k p)
    · intro p hp
      obtain ⟨h,e⟩ := mem_filter.mp hp
      exact (before (mem_chains.mp h) e).1
    · intro p hp q hq eq
      have a := mem_chains.mp (mem_filter.mp hp).1
      have b := mem_chains.mp (mem_filter.mp hq).1
      have H (t : ℕ) : p.1 t = q.1 t ∧ p.2 t = q.2 t := by
        by_cases ht : t ≤ k
        · have e := congrArg (fun x : Pair => (x.1 t,x.2 t)) eq
          simpa [cut,ht] using e
        by_cases ht' : t=k+1
        · subst t; have := a.stop; have := b.stop; omega
        have := a.pad t (by omega); have := b.pad t (by omega); omega
      exact Prod.ext (funext fun t => (H t).1) (funext fun t => (H t).2)
    · intro p hp
      have h := mem_chains.mp hp
      obtain ⟨g,a,b,ab⟩ := ok
      unfold inside at g
      have c := h.stop
      let q : Pair := (fun t => if t=k+1 then p.1 k+a else p.1 t,
                       fun t => if t=k+1 then p.2 k+b else p.2 t)
      refine ⟨q,mem_filter.mpr ⟨mem_chains.mpr ?_,?_⟩,?_⟩
      · constructor
        · simpa [q] using h.start
        · simp [q]; omega
        · intro t ht
          simpa [q,ne_of_gt ht] using h.pad t (by omega)
        · intro t ht
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|e
          · simp [q]; omega
          simpa [q,ne_of_lt ht,ne_of_lt e] using h.left t e
        · intro t ht
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|e
          · simp [q]; omega
          simpa [q,ne_of_lt ht,ne_of_lt e] using h.right t e
        · intro t ht
          simp only [q,ne_of_lt ht,ite_false]
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|e
          · omega
          exact h.band t e
      · simp [prev,q,idx,Fin.ext_iff]; omega
      · apply Prod.ext <;> funext t <;> simp only [cut,q] <;>
          split_ifs <;> first | rfl | omega | (have := h.pad t (by omega); omega)
  next bad =>
    have e : (chains s (k+1) m i j).filter (fun p => prev i k m p = ((u,v),l)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h,e⟩ := mem_filter.mp hp
      exact bad (before (mem_chains.mp h) e).2
    simp [e]

theorem count_fibers {α β : Type} (a : Finset α) (b : Finset β)
    (f : α → β) [DecidableEq β] (hf : ∀ x ∈ a, f x ∈ b) :
    (↑a.card : ℤ) = ∑ y ∈ b, ↑(a.filter (fun x => f x = y)).card := by
  simpa using (sum_fiberwise_of_maps_to hf (fun _ => (1:ℤ))).symm

theorem powers (s : Bool) (k m : ℕ) (i j : Site d) :
    (↑(chains s k m i j).card : ℤ) = coeff m (T d s ^ k) i j := by
  induction k generalizing m j with
  | zero =>
    rw [pow_zero,coeff_one]
    have eq : chains s 0 m i j = if m=0 ∧ i=j then {((fun _ => 0),(fun _ => 0))}
        else ∅ := by
      ext p
      rw [mem_chains]
      constructor
      · intro h
        have := h.start; have := h.stop
        rw [ite_eq_left (show m=0 ∧ i=j by rw [Fin.ext_iff]; omega),mem_singleton]
        apply Prod.ext <;> funext t <;> cases t with
        | zero => simp_all
        | succ t => have e := h.pad (t+1) (by omega); simp [e]
      · split
        next h =>
          rw [mem_singleton]
          rintro rfl
          constructor <;> simp [h,rising]
        · simp
    rw [eq]
    by_cases hm : m=0 <;> by_cases hij : i=j <;> simp [hm,hij,Matrix.one_apply]
  | succ k ih =>
    have H (p) (hp : p ∈ chains s (k+1) m i j) :
        prev i k m p ∈ antidiagonal m ×ˢ (univ : Finset (Site d)) := by
      have h := mem_chains.mp hp
      have l : p.1 k ≤ p.1 (k+1) := mono h.left (by omega) le_rfl
      have r : p.2 k ≤ p.2 (k+1) := mono h.right (by omega) le_rfl
      exact mem_product.mpr ⟨mem_antidiagonal.mpr
        (Nat.add_sub_of_le ((Nat.add_le_add l r).trans_eq h.stop.1)),mem_univ _⟩
    rw [count_fibers _ _ _ H,sum_product,pow_succ,coeff_mul,Matrix.sum_apply]
    apply sum_congr rfl
    rintro ⟨u,v⟩ h
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro l _
    rw [fiber s k m u v i j l (mem_antidiagonal.mp h), ih]

end SolusStableHypersimplex.Transfer
