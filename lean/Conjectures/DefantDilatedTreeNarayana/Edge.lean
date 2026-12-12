import Conjectures.DefantDilatedTreeNarayana.Symbol

/-! # Evaluation and passage through a dilated edge -/
noncomputable section
namespace TreeNarayana
open Finset

abbrev Family := ℕ → Kernel

/-- Adding k steps at either end deforms by k. -/
structure Eval (U : Family) : Prop where
  left : ∀ n k h j L, k+j ≤ L →
    (∑ i ∈ range (L+1), U n h i * walk k i j) = U (n+k) h j
  right : ∀ n k h j L, k+h ≤ L →
    (∑ i ∈ range (L+1), U n i j * walk k h i) = U (n+k) h j

structure State (U : Family) (d : ℕ) : Prop where
  eval : Eval U
  good : Good (U 0) d
  full : Full (U 0 0 0) d

variable {U : Family} {d : ℕ}

theorem State.deform (s : State U d) (k) : Good (U k) (d+k) :=
  good_comp s.good (walk_good k) (fun h j L hl => by
    simpa using s.eval.left 0 k h j L hl)

def edge (U : Family) (m : ℕ) : Kernel :=
  fun h j => ∑ k ∈ range (m+1), U k 0 0 * walk (m-k) h j

theorem State.edge_nn (s : State U d) (m h j) : NN (edge U m h j) := by
  intro a b
  rw [edge,cf_sum]
  exact sum_nonneg fun k _ => ((s.deform k).nn 0 0).mul (walk_nn _ _ _) a b

theorem State.edge_pos (s : State U d) (m h j a b) :
    0 < cf (edge U m h j) a b ↔
    a+b+h = d+m+j ∧ a ≤ d+m ∧ b ≤ d+m ∧ j ≤ h+m ∧ h ≤ j+m := by
  rw [edge, cf_sum, sum_pos_iff_of_nonneg (fun k _ =>
    ((s.deform k).nn 0 0).mul (walk_nn _ _ _) a b)]
  constructor
  · rintro ⟨k,hk,hp⟩
    have hh := s.deform k
    obtain ⟨i,l,hi,hl,h1,h2⟩ := (cf_pos_mul (hh.nn 0 0) (walk_nn _ _ _) a b).mp hp
    have := hh.deg h1
    have := (walk_pos ..).mp h2
    simp at hk
    omega
  · rintro ⟨he,ha,hb,hj,hh⟩
    refine ⟨0,by simp,?_⟩
    rw [Nat.sub_zero,cf_pos_mul (s.good.nn 0 0) (walk_nn _ _ _)]
    let i := min a (min m (m+j-h))
    let l := m+j-h-i
    -- Pick i,l within both exponent capacities.
    refine ⟨i,l,?_,?_,s.full _ _ ?_,(walk_pos ..).mpr ?_⟩ <;> dsimp only [l,i] <;> omega

theorem State.edge_box (s : State U d) (m M) (p : V → ℕ) :
    0 < ar (sym (edge U m) M) p ↔
    box (d+m+M) (M-m) (M+m) ![d+m,d+m,M+m,M] p := by
  have E : (∀ i, p i ≤ (![d+m,d+m,M+m,M] : V → ℕ) i) ↔
      p 0 ≤ d+m ∧ p 1 ≤ d+m ∧ p 2 ≤ M+m ∧ p 3 ≤ M := by
    constructor
    · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
    rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i <;> assumption
  simp only [ar,sym,box,band,mass4,E]
  split
  · rw [s.edge_pos]; omega
  rw [cf_zero]
  exact iff_of_false (lt_irrefl _) (by rintro ⟨_,⟨_,_,_,hu⟩,_⟩; contradiction)

def plus (U : Family) (m M L h u : ℕ) :=
  link (sym (U 0) L) (sym (walk (m+1)) M) (L+1+h) 0 u

def minus (U : Family) (m M L h u : ℕ) :=
  link (sym (walk (m+1)) (M+L+1)) (sym (U 0) 0) (L+u) h 0

theorem State.plus_dl (s : State U d) (m M L) : DL (ar (plus U m M L)) := by
  have hl := (link_pair (s.good L) (walk_good (m+1) M)).1
  unfold ar plus
  simpa only [zero_add] using dl_up (slice_left hl) 0 0 (L+1) 0

theorem State.minus_dl (s : State U d) (m M L) :
    DL (fun p : V → ℕ => cf (minus U m M L (p 2) (p 3)) (1+p 0) (1+p 1)) := by
  have hl := (link_pair (walk_good (m+1) (M+L+1)) (s.good 0)).1
  simpa only [minus,zero_add] using dl_up (slice_right hl) 1 1 0 L

theorem plus_eq (ev : Eval U) (m M L h u) (hl : m ≤ L) (hs : M ≤ h+u) :
    plus U m M L h u = sym (edge U m) M h u := by
  unfold plus link
  by_cases hu : u ≤ M
  · rw [← sum_range_reflect _ (L+1+h+1)]
    rw [← sum_subset (s₁ := range (L+1)) (range_mono (by omega)) (by
      intro i hi hn
      simp at hi hn
      have hh : L+1+h-(L+1+h+1-1-i) = i := by omega
      rw [sym,hh,ite_eq_right (by omega),zero_mul])]
    rw [← sum_range_reflect _ (L+1)]
    have E (i) (hi : i ∈ range (L+1)) :
        L+1+h+1-1-(L+1-1-i) = h+i+1 := by simp at hi; omega
    conv_rhs => rw [sym, ite_eq_left hu]
    calc
      _ = ∑ i ∈ range (L+1), U 0 0 i *
          (∑ k ∈ range (m+1), walk k i 0 * walk (m-k) h (M-u)) := by
        refine sum_congr rfl fun i hi => ?_
        have h1 := mem_range.mp hi
        have h2 : L+1+h-(h+i+1) = L-i := by omega
        have h3 := crossing walk 1 B walk0 walkL (m+1) h (M-u) (by omega) i
        rw [E i hi,h2,sym,sym,ite_eq_left (by omega),ite_eq_left hu,
          show L-(L-i) = i by omega,h3,ite_eq_right (by omega),add_zero,one_mul,
          Nat.add_sub_cancel]
      _ = _ := by
        simp only [mul_sum,← mul_assoc]
        rw [sum_comm,edge]
        exact sum_congr rfl fun k hk => by
          rw [← sum_mul,ev.left 0 k 0 0 L (by simp at hk;omega),zero_add]
  simp [sym,hu]


set_option maxHeartbeats 800000 in
theorem minus_eq (ev : Eval U) (m M L h u) (hl : m+1 ≤ L) (hs : h+u ≤ M+1) :
    minus U m M L h u = B * sym (edge U m) M h u +
      (if h+u = M+1 then U (m+1) 0 0 else 0) := by
  unfold minus link
  have E (i) (hi : i ∈ range (L+u+1)) :
      sym (walk (m+1)) (M+L+1) h (L+u-i) * sym (U 0) 0 i 0 =
      U 0 i 0 * walk (m+1) h (M+1-u+i) := by
    have := mem_range.mp hi
    rw [sym,sym,ite_eq_left (by omega),ite_eq_left le_rfl,
      show M+L+1-(L+u-i) = M+1-u+i by omega, Nat.sub_zero, mul_comm]
  rw [sum_congr rfl E]
  by_cases hu : u ≤ M
  · conv_rhs => rw [sym, ite_eq_left hu]
    have H (i) :
        walk (m+1) h (M+1-u+i) =
        B * (∑ k ∈ range (m+1), walk k 0 i * walk (m-k) h (M-u)) +
        (if h+u = M+1 then walk (m+1) 0 i else 0) := by
      have hh := crossing (fun n a b => walk n b a) B 1
        (fun i j => by simp [eq_comm]) (fun n i j => walkR n j i)
        (m+1) (M-u) h (by omega) i
      rw [show M-u+i+1 = M+1-u+i by omega, Nat.add_sub_cancel] at hh
      simpa only [show h=M-u+1 ↔ h+u=M+1 by omega] using hh
    simp only [H, mul_add, sum_add_distrib]
    apply congrArg₂ (· + ·)
    · simp_rw [mul_left_comm (U 0 _ 0) B]
      rw [← mul_sum]
      apply congrArg (B * ·)
      simp only [mul_sum,← mul_assoc]
      rw [sum_comm,edge]
      exact sum_congr rfl fun k hk => by
        rw [← sum_mul,ev.right 0 k 0 0 (L+u) (by simp at hk;omega),zero_add]
    · split
      · rw [ev.right 0 (m+1) 0 0 (L+u) (by omega),zero_add]
      simp
  have hh : h = 0 := by omega
  have hu' : u = M+1 := by omega
  subst h u
  simpa [sym] using ev.right 0 (m+1) 0 0 (L+(M+1)) (by omega)

theorem State.edge_good (s : State U d) (m : ℕ) : Good (edge U m) (d+m) := by
  intro M
  have hn (p : V → ℕ) : 0 ≤ ar (sym (edge U m) M) p := by
    unfold ar sym
    split
    · exact s.edge_nn _ _ _ _ _
    simp
  refine ⟨box_dl hn (s.edge_box m M) ?_,?_⟩
  · let L := m+1
    apply seam (M := M) (fun a b => cf (U (m+1) 0 0) (1+a) (1+b))
        (fun a b => (s.deform _).nn _ _ _ _) (s.plus_dl m M L) (s.minus_dl m M L)
    · intro p hp
      rw [ar,ar,plus_eq s.eval m M L _ _ (by unfold L; omega) hp]
    · intro p hp
      unfold band at hp
      rw [ar,minus_eq s.eval m M L _ _ le_rfl (by omega),ite_eq_right (by omega),
        add_zero, Nat.add_comm 1 (p 0), Nat.add_comm 1 (p 1),cf_B]
      simp
    · intro p hp
      unfold band at hp
      rw [ar,minus_eq s.eval m M L _ _ le_rfl (by omega),ite_eq_left hp,cf_add,cf_B]
      simp [add_comm 1]
  · intro p hp
    exact ((s.edge_box m M p).mp (lt_of_le_of_ne (hn _) hp.symm)).1

end TreeNarayana
