import Conjectures.SunCyclicSums
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
/-! # Sun's cyclic adjacent sums: the local prefix lemma
Here walks have integer labels; inequalities and collisions are checked before reduction.
-/
namespace SunEvenPrime

def links : List ℤ → List ℤ
  | x :: y :: xs => (x+y) :: links (y::xs)
  | _ => []

def seq (u : ℕ → ℤ) (n : ℕ) := (List.range n).map u
def S (u : ℕ → ℤ) (j : ℕ) := u j + u (j+1)
def H (u : ℕ → ℤ) (j : ℕ) := u (j+2) - u j

def Route (u : ℕ → ℤ) (F : ℤ) (j : ℕ) (l : List ℤ) : Prop :=
  l.Perm (seq u (j+3)) ∧ l.head? = some (u 2) ∧ l.getLast? = some (u (j+2)) ∧
  (links l).Nodup ∧ ∀ z ∈ links l, S u 0 ≤ z ∧ z ≤ S u (j+1) ∧ z ≠ F

def Blocked (u : ℕ → ℤ) (F : ℤ) (t : ℕ) : Prop :=
  ∀ j ≤ t, ∀ l, ¬ Route u F j l

variable {u : ℕ → ℤ} {F : ℤ} {t : ℕ}

lemma sdiff (u : ℕ → ℤ) (j : ℕ) : S u (j+1) = S u j + H u j := by
  unfold S H; rw [show j+1+1=j+2 by omega]; omega

lemma rise (p : ∀ i, 0 < H u i) : StrictMono (S u) :=
  strictMono_nat_of_lt_succ fun i => by rw [sdiff]; exact lt_add_of_pos_right _ (p i)

lemma seq_split (u : ℕ → ℤ) (a b : ℕ) :
    seq u (a+b) = seq u a ++ seq (fun i => u (a+i)) b := by
  induction b with
  | zero => simp [seq]
  | succ b ih =>
    rw [← Nat.add_assoc, show seq u (a+b+1) = seq u (a+b) ++ [u (a+b)] by
      simp [seq, List.range_succ], ih]
    simp [seq, List.range_succ]

lemma shift (p : ∀ i, 0 < H u i) (b : Blocked u F t)
    (ht : 5 ≤ t) (hf : S u t < F)
    (e1 : H u 1 = H u 0) (e2 : H u 2 = H u 0) (e4 : H u 4 = H u 0) :
    Blocked (fun i => u (4+i)) F (t-4) := by
  rintro j hj l ⟨perm,head,last,nd,ok⟩
  have lh : S u 4 ≤ S u t := (rise p).monotone (by omega)
  have hs : ∀ z ∈ links l, S u 4 ≤ z ∧ z ≤ S u (4+j+1) ∧ z ≠ F := ok
  have hn : ∀ z < S u 4, z ∉ links l :=
    fun z hz hm => (not_lt_of_ge (hs z hm).1) hz
  have hi : S u 4 ≤ S u (4+j+1) := (rise p).monotone (by omega)
  apply b (4+j) (by omega) (u 2 :: u 3 :: u 0 :: u 1 :: l)
  have ep : (u 2 :: u 3 :: u 0 :: u 1 :: l).Perm (seq u (4+j+3)) := by
    rw [Nat.add_assoc, seq_split]
    exact ((show List.Perm ([2,3,0,1] : List ℕ) (List.range 4) by decide).map u).append perm
  refine ⟨ep, rfl, ?_, ?_, ?_⟩
  · cases l with
    | nil => cases head
    | cons x xs => simpa [List.getLast?, Nat.add_assoc] using last
  · cases l with
    | nil => cases head
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst x
      simp only [links, List.nodup_cons, List.mem_cons, not_or]
      have h0 := p 0; have h3 := p 3
      norm_num [S, H] at h0 h3 e1 e2 e4 hn ⊢
      repeat' first | assumption | constructor | apply hn | omega
  · cases l with
    | nil => cases head
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst x
      intro z hz
      simp only [links, List.mem_cons] at hz
      have h0 := p 0; have h3 := p 3
      rcases hz with h|h|h|h|h
      all_goals
        norm_num [S,H] at h0 h3 e1 e2 e4 lh hi h hf ⊢
      all_goals try omega
      have hh := hs z h
      norm_num [S] at hh
      omega


set_option maxHeartbeats 1500000 in
private lemma test2103 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 1 ≤ t) (hf : F = S u t + H u 0)
    : H u 1 = H u 0 ∨ (t = 1 ∧ H u 1 = 2 * H u 0) := by
  by_contra ng
  have above : (t = 1 ∧ F = S u 1 + H u 0) ∨ (1 < t ∧ S u 2 < F) := by
    by_cases h : t = 1
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 2 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  apply b 1 ht ([2,1,0,3].map u)
  refine ⟨(show List.Perm ([2,1,0,3] : List ℕ) (List.range 4) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above  pos0 pos1 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above  pos0 pos1 hz ⊢
    omega

set_option maxHeartbeats 1500000 in
private lemma test23014 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 2 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    : H u 2 = H u 0 ∨ (t = 2 ∧ H u 2 = 2 * H u 0) := by
  by_contra ng
  have above : (t = 2 ∧ F = S u 2 + H u 0) ∨ (2 < t ∧ S u 3 < F) := by
    by_cases h : t = 2
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 3 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  have pos2 := p 2
  apply b 2 ht ([2,3,0,1,4].map u)
  refine ⟨(show List.Perm ([2,3,0,1,4] : List ℕ) (List.range 5) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above h1 pos0 pos1 pos2 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above h1 pos0 pos1 pos2 hz ⊢
    omega

set_option maxHeartbeats 1500000 in
lemma test2541036 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 4 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    (h2 : H u 2 = H u 0)
    : H u 3 = H u 4 ∨ H u 3 = H u 0 + H u 4 ∨ (t = 4 ∧ H u 4 = H u 0 + H u 3) := by
  by_contra ng
  have above : (t = 4 ∧ F = S u 4 + H u 0) ∨ (4 < t ∧ S u 5 < F) := by
    by_cases h : t = 4
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 5 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  have pos2 := p 2
  have pos3 := p 3
  have pos4 := p 4
  apply b 4 ht ([2,5,4,1,0,3,6].map u)
  refine ⟨(show List.Perm ([2,5,4,1,0,3,6] : List ℕ) (List.range 7) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above h1 h2 pos0 pos1 pos2 pos3 pos4 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above h1 h2 pos0 pos1 pos2 pos3 pos4 hz ⊢
    omega

set_option maxHeartbeats 1500000 in
private lemma test2105436 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 4 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    (h2 : H u 2 = H u 0)
    : H u 3 ≠ H u 0 + H u 4 ∨ H u 4 = H u 0 := by
  by_contra ng
  have above : (t = 4 ∧ F = S u 4 + H u 0) ∨ (4 < t ∧ S u 5 < F) := by
    by_cases h : t = 4
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 5 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  have pos2 := p 2
  have pos3 := p 3
  have pos4 := p 4
  apply b 4 ht ([2,1,0,5,4,3,6].map u)
  refine ⟨(show List.Perm ([2,1,0,5,4,3,6] : List ℕ) (List.range 7) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above h1 h2 pos0 pos1 pos2 pos3 pos4 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above h1 h2 pos0 pos1 pos2 pos3 pos4 hz ⊢
    omega

set_option maxHeartbeats 1500000 in
private lemma test2501436 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 4 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    (h2 : H u 2 = H u 0)
    : H u 3 ≠ H u 4 ∨ H u 3 = H u 0 ∨ H u 3 = 2 * H u 0 := by
  by_contra ng
  have above : (t = 4 ∧ F = S u 4 + H u 0) ∨ (4 < t ∧ S u 5 < F) := by
    by_cases h : t = 4
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 5 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  have pos2 := p 2
  have pos3 := p 3
  have pos4 := p 4
  apply b 4 ht ([2,5,0,1,4,3,6].map u)
  refine ⟨(show List.Perm ([2,5,0,1,4,3,6] : List ℕ) (List.range 7) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above h1 h2 pos0 pos1 pos2 pos3 pos4 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above h1 h2 pos0 pos1 pos2 pos3 pos4 hz ⊢
    omega

set_option maxHeartbeats 1500000 in
lemma test23016547 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 5 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    (h2 : H u 2 = H u 0)
    (h3 : H u 3 = 2 * H u 0)
    (h4 : H u 4 = 2 * H u 0)
    : H u 5 = 2 * H u 0 ∨ (t = 5 ∧ H u 5 = 3 * H u 0) := by
  by_contra ng
  have above : (t = 5 ∧ F = S u 5 + H u 0) ∨ (5 < t ∧ S u 6 < F) := by
    by_cases h : t = 5
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 6 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  have pos2 := p 2
  have pos3 := p 3
  have pos4 := p 4
  have pos5 := p 5
  apply b 5 ht ([2,3,0,1,6,5,4,7].map u)
  refine ⟨(show List.Perm ([2,3,0,1,6,5,4,7] : List ℕ) (List.range 8) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above h1 h2 h3 h4 pos0 pos1 pos2 pos3 pos4 pos5 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above h1 h2 h3 h4 pos0 pos1 pos2 pos3 pos4 pos5 hz ⊢
    omega

set_option maxHeartbeats 1500000 in
private lemma test270341658 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 6 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    (h2 : H u 2 = H u 0)
    (h3 : H u 3 = 2 * H u 0)
    (h4 : H u 4 = 2 * H u 0)
    (h5 : H u 5 = 2 * H u 0)
    : t = 6 ∧ H u 6 = 3 * H u 0 := by
  by_contra ng
  have above : (t = 6 ∧ F = S u 6 + H u 0) ∨ (6 < t ∧ S u 7 < F) := by
    by_cases h : t = 6
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 7 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  have pos2 := p 2
  have pos3 := p 3
  have pos4 := p 4
  have pos5 := p 5
  have pos6 := p 6
  apply b 6 ht ([2,7,0,3,4,1,6,5,8].map u)
  refine ⟨(show List.Perm ([2,7,0,3,4,1,6,5,8] : List ℕ) (List.range 9) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above h1 h2 h3 h4 h5 pos0 pos1 pos2 pos3 pos4 pos5 pos6 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above h1 h2 h3 h4 h5 pos0 pos1 pos2 pos3 pos4 pos5 pos6 hz ⊢
    omega

set_option maxHeartbeats 1500000 in
lemma test2105438769 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 7 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    (h2 : H u 2 = H u 0)
    (h3 : H u 3 = H u 0)
    (h4 : H u 4 = H u 0)
    (h5 : H u 5 = H u 0)
    (h6 : H u 6 = H u 0)
    : H u 7 = H u 0 ∨ (t = 7 ∧ H u 7 = 2 * H u 0) := by
  by_contra ng
  have above : (t = 7 ∧ F = S u 7 + H u 0) ∨ (7 < t ∧ S u 8 < F) := by
    by_cases h : t = 7
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 8 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  have pos2 := p 2
  have pos3 := p 3
  have pos4 := p 4
  have pos5 := p 5
  have pos6 := p 6
  have pos7 := p 7
  apply b 7 ht ([2,1,0,5,4,3,8,7,6,9].map u)
  refine ⟨(show List.Perm ([2,1,0,5,4,3,8,7,6,9] : List ℕ) (List.range 10) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above h1 h2 h3 h4 h5 h6 pos0 pos1 pos2 pos3 pos4 pos5 pos6 pos7 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above h1 h2 h3 h4 h5 h6 pos0 pos1 pos2 pos3 pos4 pos5 pos6 pos7 hz ⊢
    omega

set_option maxHeartbeats 1500000 in
private lemma test2301876549 (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 7 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    (h2 : H u 2 = H u 0)
    (h3 : H u 3 = 2 * H u 0)
    (h4 : H u 4 = H u 0)
    (h5 : H u 5 = H u 0)
    (h6 : H u 6 = H u 0)
    : H u 7 = H u 0 ∨ H u 7 = 2 * H u 0 ∨ (t = 7 ∧ H u 7 = 3 * H u 0) := by
  by_contra ng
  have above : (t = 7 ∧ F = S u 7 + H u 0) ∨ (7 < t ∧ S u 8 < F) := by
    by_cases h : t = 7
    · exact .inl ⟨h,by rw [hf,h]⟩
    · have he : S u 8 ≤ S u t := (rise p).monotone (by omega)
      have := p 0; exact .inr ⟨by omega,by omega⟩
  have pos0 := p 0
  have pos1 := p 1
  have pos2 := p 2
  have pos3 := p 3
  have pos4 := p 4
  have pos5 := p 5
  have pos6 := p 6
  have pos7 := p 7
  apply b 7 ht ([2,3,0,1,8,7,6,5,4,9].map u)
  refine ⟨(show List.Perm ([2,3,0,1,8,7,6,5,4,9] : List ℕ) (List.range 10) by decide).map u,
    rfl, rfl, ?_, ?_⟩
  · norm_num [List.nodup_cons, links, S, H] at ng above h1 h2 h3 h4 h5 h6 pos0 pos1 pos2 pos3 pos4 pos5 pos6 pos7 ⊢
    omega
  · simp only [List.map_cons, List.map_nil, links, List.mem_cons, List.not_mem_nil]
    intro z hz
    norm_num [S, H] at ng above h1 h2 h3 h4 h5 h6 pos0 pos1 pos2 pos3 pos4 pos5 pos6 pos7 hz ⊢
    omega

/-- Consequences of an unrepairable initial segment. The exceptional lengths
refer to the index t of the large jump, not the number of vertices. -/
structure Shape (u : ℕ → ℤ) (t : ℕ) (k : ℤ) : Prop where
  first : ∀ i < t, i < 3 → H u i = H u 0
  gap : ∀ i < t, H u i = H u 0 ∨ H u i = 2 * H u 0 ∨ (t = 4 ∧ i = 3 ∧ H u i = k)
  term : t = 3 ∨ t = 4 ∨ k = H u 0 ∨ k = 2 * H u 0
  four : t = 4 → H u 3 = k ∨ (H u 3 = 2 * H u 0 ∧ k = H u 0)
  five : t = 5 → k = 2 * H u 0 → H u 4 = 2 * H u 0
  seven : t = 7 → H u 4 = H u 0 ∧ H u 6 = H u 0
  nine : t = 9 → k = 2 * H u 0 → H u 8 = 2 * H u 0

set_option maxHeartbeats 2500000 in
theorem prefix_shape (b : Blocked u F t) (p : ∀ i, 0 < H u i) (ht : 1 ≤ t)
    (hf : F = S u t + H u 0) {k : ℤ} (hk : 0 < k) (last : H u t = H u 0 + k) :
    Shape u t k := by
  induction t using Nat.strong_induction_on generalizing u with
  | h t ih =>
    have g := p 0
    have e1 := test2103 b p ht hf
    by_cases t1 : t = 1
    · subst t
      constructor
      · intro i hi _
        rw [show i = 0 by omega]
      · intro i hi
        rw [show i = 0 by omega]; exact .inl rfl
      all_goals omega
    have h1 : H u 1 = H u 0 := by omega
    have e2 := test23014 b p (by omega) hf h1
    by_cases t2 : t = 2
    · subst t
      constructor
      · intro i hi _
        interval_cases i <;> omega
      · intro i hi
        interval_cases i <;> omega
      all_goals omega
    have h2 : H u 2 = H u 0 := by omega
    have first : ∀ i < t, i < 3 → H u i = H u 0 := by
      intro i _ hi
      interval_cases i <;> omega
    by_cases t3 : t = 3
    · constructor
      · exact first
      · intro i hi; exact .inl (first i hi (by omega))
      all_goals omega
    have a := test2541036 b p (by omega) hf h1 h2
    have c := test2105436 b p (by omega) hf h1 h2
    have d := test2501436 b p (by omega) hf h1 h2
    have px := p 3
    have py := p 4
    by_cases t4 : t = 4
    · subst t
      constructor
      · exact first
      · intro i hi
        interval_cases i <;> omega
      all_goals omega
    have hx : H u 3 = H u 0 ∨ H u 3 = 2 * H u 0 := by omega
    have hy : H u 4 = H u 0 ∨ (H u 3 = 2 * H u 0 ∧ H u 4 = 2 * H u 0) := by omega
    clear a c d e1 e2
    rcases hy with h4 | ⟨h3,h4⟩
    · have lt : 5 ≤ t := by omega
      have sub := shift p b lt (by omega) h1 h2 h4
      let v := fun i => u (4+i)
      have hv : ∀ i, H v i = H u (4+i) := fun _ => rfl
      have hs : S v (t-4) = S u t := by
        change S u (4+(t-4)) = _
        rw [show 4+(t-4) = t by omega]
      have sh : Shape v (t-4) k :=
        ih (t-4) (by omega) sub (fun i => p (4+i)) (by omega)
          (by rw [hs, hv]; change F = S u t + H u 4; omega)
          (by rw [hv,hv,show 4+(t-4) = t by omega]; change H u t = H u 4 + k; omega)
      have h7 : 7 ≤ t → (H u 7 = H u 0 ∨ H u 7 = 2 * H u 0 ∨
          (t = 7 ∧ H u 7 = 3 * H u 0)) := by
        intro tl
        have h5 : H u 5 = H u 4 := sh.first 1 (by omega) (by omega)
        have h6 : H u 6 = H u 4 := sh.first 2 (by omega) (by omega)
        rcases hx with e | e
        · have := test2105438769 b p tl hf h1 h2 e h4 (by omega) (by omega)
          omega
        · exact test2301876549 b p tl hf h1 h2 e h4 (by omega) (by omega)
      have term := sh.term
      rw [hv] at term
      change t-4 = 3 ∨ t-4 = 4 ∨ k = H u 4 ∨ k = 2 * H u 4 at term
      constructor
      · exact first
      · intro i hi
        by_cases small : i < 4
        · interval_cases i <;> omega
        have hg := sh.gap (i-4) (by omega)
        simp only [hv, Nat.add_zero, show 4+(i-4) = i by omega] at hg
        rcases hg with he|he|⟨he,hj,_⟩
        · omega
        · omega
        · rw [show i = 7 by omega]; have := h7 (by omega); omega
      · by_cases te : t = 7
        · subst t; have := h7 (by omega); omega
        by_cases tt : t = 8
        · have a7 := h7 (by omega)
          have a4 : H u 7 = k ∨ (H u 7 = 2 * H u 4 ∧ k = H u 4) :=
            sh.four (by omega)
          omega
        omega
      · omega
      · intro t5
        have firststep := test2103 sub (fun i => p (4+i)) (by omega)
          (by rw [hs,hv]; change F = S u t + H u 4; omega)
        change H u 5 = H u 4 ∨ (_ ∧ H u 5 = 2 * H u 4) at firststep
        subst t; omega
      · intro eq
        have h6 : H u 6 = H u 4 := sh.first 2 (by omega) (by omega)
        omega
      · intro eq he
        have h8 : H u 8 = 2 * H u 4 := sh.five (by omega) (by change k = 2 * H u 4; omega)
        omega
    · have e5 := test23016547 b p (by omega) hf h1 h2 h3 h4
      by_cases t5 : t = 5
      · subst t
        constructor
        · exact first
        · intro i hi
          interval_cases i <;> omega
        all_goals omega
      have e6 := test270341658 b p (by omega) hf h1 h2 h3 h4 (by omega)
      have t6 := e6.1
      subst t
      constructor
      · exact first
      · intro i hi
        interval_cases i <;> omega
      all_goals omega

private lemma climb (p : ∀ i, 0 < H u i) {a b : ℕ} (h : a ≤ b) (e : a % 2 = b % 2) :
    u a ≤ u b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases c : a = b
    · exact le_of_eq (congrArg u c)
    have h' := ih (b-2) (by omega) (by omega) (by omega)
    have hp := p (b-2)
    unfold H at hp
    rw [show b-2+2 = b by omega] at hp
    omega

/- Two opposed prefix obstructions cannot have unequal first gaps. -/
set_option maxHeartbeats 1600000 in
theorem not_smaller {v : ℕ → ℤ} {n w : ℕ}
    (p : ∀ i, 0 < H u i) (ev : n % 2 = 0)
    (odd : Odd (S u n - S u 0)) (size : n = t+w+1) (ht : 1 ≤ t)
    (d : S u t = u 0 + u (n-1))
    (big : H u t = H u 0 + H v 0)
    (rev : ∀ j < n, H v j = H u (n-1-j))
    (left : Shape u t (H v 0)) (right : Shape v w (H u 0)) :
    ¬ H u 0 < H v 0 := by
  intro small
  have g := p 0
  have r := right.term
  have l := left.term
  have w34 : w = 3 ∨ w = 4 := by omega
  have r1 := right.first 1 (by omega) (by omega)
  have r2 := right.first 2 (by omega) (by omega)
  rw [rev 1 (by omega)] at r1
  rw [rev 2 (by omega)] at r2
  rcases w34 with e|e
  · subst w
    have te : t%2 = 0 := by omega
    rw [show n-1 = t+3 by omega] at d
    rw [show n-1-2 = t+1 by omega] at r2
    have eq : u t - u 0 = H v 0 := by
      unfold H at r2 ⊢; unfold S at d
      rw [show t+1+2=t+3 by omega] at r2
      omega
    have t4 : t = 4 := by
      by_cases tt : t = 2
      · subst t; norm_num [H] at eq small; omega
      by_contra ng
      have hh := left.first 2 (by omega) (by omega)
      have cmp := climb p (a := 6) (b := t) (by omega) (by omega)
      have pp := p 4
      norm_num [H] at hh pp g eq small l
      omega
    subst t
    have h2 := left.first 2 (by omega) (by omega)
    have h1 := left.first 1 (by omega) (by omega)
    have h3 := left.four rfl
    have h7 := rev 0 (by omega)
    rw [show n = 8 by omega] at odd h7 r1
    obtain ⟨z,hz⟩ := odd
    norm_num [S, H] at h7 r1 r2 big hz h1 h2 h3 eq small g
    omega
  · subst w
    rw [show n-1 = t+4 by omega] at d
    rw [show n-1-2 = t+2 by omega] at r2
    have eq : u (t+1) - u 0 = H u 0 + 2 * H v 0 := by
      unfold H at r2 big ⊢
      rw [show t+2+2=t+4 by omega] at r2
      unfold S at d
      omega
    have t5 : 5 ≤ t := by
      by_contra ng
      rcases (show t = 1 ∨ t = 3 by omega) with e|e
      · subst t; norm_num [H] at eq small g; omega
      · subst t
        have h2 := left.first 2 (by omega) (by omega)
        norm_num [H] at eq small g h2; omega
    have k : H v 0 = 2 * H u 0 := by omega
    have h2 := left.first 2 (by omega) (by omega)
    have h4 := left.gap 4 (by omega)
    have t9 : t ≤ 9 := by
      by_contra ng
      have h6 := left.gap 6 (by omega)
      have h8 := left.gap 8 (by omega)
      have h10 := p 10
      have cmp := climb p (a := 12) (b := t+1) (by omega) (by omega)
      norm_num [H] at h2 h4 h6 h8 h10 eq k g
      omega
    rcases (show t = 5 ∨ t = 7 ∨ t = 9 by omega) with tt|tt|tt
    · subst t; norm_num [H] at eq h2 h4 k g; omega
    · subst t
      obtain ⟨h4', h6⟩ := left.seven rfl
      norm_num [H] at eq h2 h4' h6 k g; omega
    · subst t
      have h8 := left.nine rfl k
      have h6 := left.gap 6 (by omega)
      norm_num [H] at eq h2 h4 h6 h8 k g
      omega

/-- The gap conclusion of a step of one. The two walks are read from
opposite ends, with the second one negated. -/
theorem step_one {v : ℕ → ℤ} {n w : ℕ}
    (p : ∀ i, 0 < H u i) (q : ∀ i, 0 < H v i)
    (ev : n % 2 = 0) (odd : Odd (S u n - S u 0))
    (size : n = t+w+1) (ht : 1 ≤ t) (hw : 1 ≤ w)
    (d : S u t = u 0 + u (n-1)) (e : S v w = v 0 + v (n-1))
    (big : H u t = H u 0 + H v 0)
    (rev : ∀ j < n, H v j = H u (n-1-j))
    (b : Blocked u (S u t + H u 0) t)
    (c : Blocked v (S v w + H v 0) w) :
    H u 0 = H v 0 ∧ ∀ j < n, H u j = H u 0 ∨ H u j = 2 * H u 0 := by
  have inv : ∀ j < n, H u j = H v (n-1-j) := by
    intro j hj
    rw [rev _ (by omega), show n-1-(n-1-j) = j by omega]
  have jump : H v w = H v 0 + H u 0 := by
    rw [rev _ (by omega), show n-1-w = t by omega, big, add_comm]
  have left := prefix_shape b p ht rfl (q 0) big
  have right := prefix_shape c q hw rfl (p 0) jump
  have same : S u n - S u 0 = S v n - S v 0 := by
    have aux : ∀ j ≤ n, S u j - S u 0 = S v n - S v (n-j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro h
        have a := ih (by omega)
        have z := sdiff v (n-1-j)
        rw [show n-1-j+1 = n-j by omega] at z
        rw [sdiff, inv _ (by omega), show n-j.succ = n-1-j by omega]
        omega
    simpa using aux n le_rfl
  have no := not_smaller p ev odd size ht d big rev left right
  rw [same] at odd
  have no' := not_smaller q ev odd (show n = w+t+1 by omega) hw e jump inv right left
  have eq : H u 0 = H v 0 := by omega
  refine ⟨eq, ?_⟩
  intro j hj
  rcases lt_trichotomy j t with lt|rfl|gt
  · have := left.gap j lt; omega
  · omega
  · have := right.gap (n-1-j) (by omega)
    rw [inv _ hj]; omega

end SunEvenPrime

namespace SunEvenPrime
open SunCyclicSums
section

variable {p n : ℕ} {u : ℕ → ℤ}

lemma enumerate {A : Finset (ZMod p)} (card : A.card = n)
    (v : ℕ → ZMod p) (mem : ∀ i < n, v i ∈ A)
    (inj : ∀ i < n, ∀ j < n, v i = v j → i = j) :
    Set.BijOn v (Set.Iio n) (↑A : Set (ZMod p)) := by
  have iv : Set.InjOn v ↑(Finset.range n) := by
    rw [Finset.coe_range]
    exact fun i hi j hj => inj i hi j hj
  have full : (Finset.range n).image v = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact mem i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn iv, Finset.card_range, card]
  rw [Finset.coe_range] at iv
  refine ⟨fun i hi => mem i hi, iv, ?_⟩
  intro x hx
  have h : x ∈ (Finset.range n).image v := full.symm ▸ (show x ∈ A from hx)
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  exact ⟨i, Finset.mem_range.mp hi, he⟩

lemma short_inj {a b d : ℤ} (ha : d ≤ a) (ha' : a < d+p)
    (hb : d ≤ b) (hb' : b < d+p) (e : (a : ZMod p) = b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := Int.le_of_dvd (by omega : 0 < b-a)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp e)
    omega
  · exact h
  · have := Int.le_of_dvd (by omega : 0 < a-b)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub b a p).mp e.symm)
    omega

lemma links_snoc {l : List ℤ} {x : ℤ} (last : l.getLast? = some x) (y : ℤ) :
    links (l ++ [y]) = links l ++ [x+y] := by
  induction l with
  | nil => cases last
  | cons z zs ih =>
    cases zs with
    | nil => simp at last; subst x; rfl
    | cons w ws =>
      have h : (w :: ws).getLast? = some x := last
      exact congrArg (List.cons (z+w)) (ih h)

lemma link_at (l : List ℤ) (i : ℕ) (hi : i+1 < l.length) :
    ∃ h : i < (links l).length, (links l)[i] = l[i] + l[i+1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases l with
    | nil => simp at hi
    | cons y ys =>
      cases i with
      | zero => exact ⟨by simp [links], rfl⟩
      | succ i =>
        obtain ⟨h,e⟩ := ih i (by simp only [List.length_cons] at hi ⊢; omega)
        exact ⟨by simp [links] at h ⊢; omega, e⟩

/-- A forbidden repair would already give the desired cycle. -/
def NoWay (u : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ (l : List ℤ) (x y : ℤ), l.Perm (seq u n) →
    l.head? = some x → l.getLast? = some y →
    (links l).Nodup → x+y ∉ links l →
    S u 0 ≤ x+y → x+y < S u n →
    (∀ z ∈ links l, S u 0 ≤ z ∧ z < S u n) → False

lemma noWay_of {A : Finset (ZMod p)} (bad : ¬ HasCycle A)
    (card : A.card = n) (size : 2 < n)
    (f : ℤ → ZMod p)
    (faithful : ∀ a b c d, f a + f b = f c + f d →
      ((a+b : ℤ) : ZMod p) = ((c+d : ℤ) : ZMod p))
    (mem : ∀ i < n, f (u i) ∈ A)
    (inj : ∀ i < n, ∀ j < n, f (u i) = f (u j) → i = j)
    (span : S u n = S u 0 + p) : NoWay u n := by
  intro l x y perm head last nd avoid lo hi bounds
  have len : l.length = n := perm.length_eq.trans (by simp [seq])
  have uniq : (l.map f).Nodup := by
    rw [(perm.map f).nodup_iff]
    unfold seq
    rw [List.map_map]
    exact List.nodup_range.map_on fun i a j b => inj i (List.mem_range.mp a) j (List.mem_range.mp b)
  let w := l ++ [x]
  let v (i : ℕ) := f (w[i]?.getD x)
  have wl : w.length = n+1 := by simp [w,len]
  have vw (i : ℕ) (h : i ≤ n) : v i = f w[i] := by
    unfold v
    rw [List.getElem?_eq_getElem (by omega : i < w.length)]
    rfl
  have vl (i : ℕ) (h : i < n) : v i = f l[i] := by
    rw [vw i h.le]
    exact congrArg f (List.getElem_append_left (by omega))
  have ok : (links w).Nodup := by
    rw [show links w = _ from links_snoc last x, add_comm y]
    simp [List.nodup_append,nd]
    intro a ha e
    exact avoid (e ▸ ha)
  have bd : ∀ z ∈ links w, S u 0 ≤ z ∧ z < S u 0 + p := by
    rw [show links w = _ from links_snoc last x, add_comm y, ← span]
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact bounds _ h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨lo, hi⟩
  apply bad
  refine ⟨by omega, v, ?_, ?_, ?_⟩
  · rw [card]
    apply enumerate card
    · intro i hi
      rw [vl i hi]
      obtain ⟨j,hj,h⟩ := List.mem_map.mp (perm.mem_iff.mp
        (List.getElem_mem (show i < l.length by omega)))
      rw [← h]
      exact mem _ (List.mem_range.mp hj)
    · intro i hi j hj he
      rw [vl i hi, vl j hj] at he
      apply (uniq.getElem_inj_iff (hi := by simp; omega) (hj := by simp; omega)).mp
      simpa only [List.getElem_map] using he
  · rw [card, vw n le_rfl, vl 0 (by omega)]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at head
    simp [w, List.getElem_append_right (show l.length ≤ n by omega),len, Option.some.inj head]
  · rw [card]
    intro i hi j hj he
    change i < n at hi
    change j < n at hj
    change v i + v (i+1) = v j + v (j+1) at he
    rw [vw i hi.le, vw _ hi, vw j hj.le, vw _ hj] at he
    obtain ⟨a,ai⟩ := link_at w i (by omega)
    obtain ⟨b,bj⟩ := link_at w j (by omega)
    have bi := bd _ (List.getElem_mem a)
    have dj := bd _ (List.getElem_mem b)
    apply (ok.getElem_inj_iff (hi := a) (hj := b)).mp
    exact short_inj bi.1 bi.2 dj.1 dj.2 (by rw [ai,bj]; exact faithful _ _ _ _ he)

variable {u : ℕ → ℤ} {n : ℕ}

private def Piece (u : ℕ → ℤ) (x F : ℤ) (m : ℕ) :=
  ∃ l : List ℤ, l.Perm (seq u (m+1)) ∧ l.head? = some x ∧ l.getLast? = some (u m) ∧
    (links l).Nodup ∧ ∀ z ∈ links l, S u 0 ≤ z ∧ z < S u m ∧ z ≠ F

private lemma extend {x F : ℤ} {m : ℕ} (p : ∀ i, 0 < H u i)
    (part : Piece u x F m) (b : S u m ≠ F) : Piece u x F (m+1) := by
  obtain ⟨l, perm, head, last, nd, ok⟩ := part
  have up := rise p (Nat.lt_succ_self m)
  refine ⟨l ++ [u (m+1)], ?_, ?_, by simp, ?_, ?_⟩
  · rw [show seq u (m+1+1) = seq u (m+1) ++ [u (m+1)] by simp [seq,List.range_succ]]
    exact perm.append_right _
  · simp [List.head?_append, head]
  · rw [links_snoc last, List.nodup_append]
    refine ⟨nd, by simp, ?_⟩
    intro z hz y hy
    obtain rfl := List.mem_singleton.mp hy
    exact (ok z hz).2.1.ne
  · rw [links_snoc last]
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨a,c,d⟩ := ok _ h
      exact ⟨a,c.trans up,d⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨(rise p).monotone (Nat.zero_le m), up, b⟩

private lemma must_hit {x F : ℤ} {m : ℕ} (p : ∀ i, 0 < H u i)
    (no : NoWay u n) (eq : x + u (n-1) = F)
    (a : S u 0 ≤ F) (b : F < S u n)
    (part : Piece u x F m) (mn : m < n) :
    ∃ j, m ≤ j ∧ j < n-1 ∧ S u j = F := by
  by_contra! h
  have all : ∀ k ≥ m, k < n → Piece u x F k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => part
    | succ k hk ih =>
      intro lt
      exact extend p (ih (by omega)) (h k hk (by omega))
  obtain ⟨l, perm, head, last, nd, ok⟩ := all (n-1) (by omega) (by omega)
  rw [show n-1+1=n by omega] at perm
  apply no l x (u (n-1)) perm head last nd
  · rw [eq]
    exact fun hm => (ok _ hm).2.2 rfl
  · rw [eq]; exact a
  · rw [eq]; exact b
  · intro z hz
    exact ⟨(ok z hz).1,(ok z hz).2.1.trans (rise p (by omega))⟩

def close (u : ℕ → ℤ) (n : ℕ) := u 0 + u (n-1)
def repair (u : ℕ → ℤ) (n : ℕ) := u 2 + u (n-1)

lemma plain_hit (p : ∀ i, 0 < H u i) (no : NoWay u n) (hn : 3 < n)
    (a : S u 0 < close u n) (b : close u n < S u (n-2)) :
    ∃ j, 0 < j ∧ j < n-2 ∧ S u j = close u n := by
  obtain ⟨j,_,_,e⟩ := must_hit (x := u 0) (m := 0) (F := close u n) p no rfl a.le
    (b.trans (rise p (by omega))) ⟨[u 0], by exact List.Perm.refl _,rfl,rfl,by simp [links],
      by simp [links]⟩ (by omega)
  rw [← e] at a b
  exact ⟨j,(rise p).lt_iff_lt.mp a,(rise p).lt_iff_lt.mp b,e⟩

lemma blocked_of {t : ℕ} (p : ∀ i, 0 < H u i) (no : NoWay u n)
    (ht : t+3 ≤ n) (a : S u t < repair u n) (b : repair u n < S u (t+1)) :
    Blocked u (repair u n) t := by
  intro j hj l h
  obtain ⟨perm,head,last,nd,ok⟩ := h
  have part : Piece u (u 2) (repair u n) (j+2) := by
    refine ⟨l,perm,head,last,nd,?_⟩
    intro z hz
    exact ⟨(ok _ hz).1,((ok _ hz).2.1).trans_lt (rise p (by omega)),(ok _ hz).2.2⟩
  obtain ⟨i,_,_,e⟩ := must_hit (F := repair u n) p no rfl (((rise p).monotone (Nat.zero_le t)).trans a.le)
    (b.trans (rise p (by omega))) part (by omega)
  rw [← e] at a b
  have := (rise p).lt_iff_lt.mp a
  have := (rise p).lt_iff_lt.mp b
  omega

lemma swap_hit (p : ∀ i, 0 < H u i) (no : NoWay u n) (hn : 4 ≤ n)
    (a : S u 2 ≤ close u n) (b : repair u n < S u n) (ne : H u 0 ≠ H u 1) :
    ∃ j, S u j = repair u n := by
  have h0 := p 0; have h1 := p 1; have h2 := p 2
  have part : Piece u (u 2) (repair u n) 3 := by
    refine ⟨[u 2,u 1,u 0,u 3],
      (show List.Perm ([2,1,0,3] : List ℕ) (List.range 4) by decide).map u,
      rfl,rfl,?_,?_⟩
    · norm_num [List.nodup_cons,links,H] at ne h0 h1 ⊢
      omega
    · intro z hz
      norm_num [links,S,H,close,repair] at h0 h1 h2 hz a ⊢
      omega
  have low : S u 0 ≤ repair u n := by
    norm_num [S,close,repair,H] at a h0 h1 ⊢; omega
  obtain ⟨j,_,_,e⟩ := must_hit p no rfl low b part (by omega)
  exact ⟨j,e⟩


end

section

/-- Sorted lifts for the odd-modulus part of the argument, with no hole assumption. -/
structure OddFrame (p n r : ℕ) (a : ℕ → ℤ) : Prop where
  odd : Odd (p : ℤ)
  lt : n < p
  half : n = 2*r
  size : 2 ≤ r
  inc : StrictMono a
  roll : ∀ i, a (i+n) = a i + p

structure Frame (p n r : ℕ) (a : ℕ → ℤ) : Prop where
  prime : p.Prime
  lt : n < p
  half : n = 2*r
  size : 2 ≤ r
  inc : StrictMono a
  roll : ∀ i, a (i+n) = a i + p
  hole : 2 < a n - a (n-1)

def gap (a : ℕ → ℤ) (i : ℕ) := a (i+1) - a i
def idx (r j : ℕ) := if j%2 = 0 then j/2 else j/2+r
def U (a : ℕ → ℤ) (r j : ℕ) := a (idx r j)
def cut (a : ℕ → ℤ) (r i j : ℕ) := U a r (2*i+j)

variable {a : ℕ → ℤ} {p n r : ℕ}

lemma idx_add (r i j : ℕ) : idx r (2*i+j) = i + idx r j := by
  unfold idx
  split <;> split <;> omega

lemma cut_at (a : ℕ → ℤ) (r i j : ℕ) :
    cut a r i j = a (i+idx r j) := by
  unfold cut U; rw [idx_add]

lemma cut_sum (a : ℕ → ℤ) (r i j : ℕ) :
    S (cut a r i) j = S (U a r) (2*i+j) := rfl

lemma weave_pos (r : ℕ) (inc : StrictMono a) : ∀ j, 0 < H (U a r) j := by
  intro j
  apply sub_pos.mpr
  apply inc
  unfold idx
  split <;> split <;> omega

lemma h_cut (a : ℕ → ℤ) (r i j : ℕ) :
    H (cut a r i) j = gap a (i+idx r j) := by
  unfold H gap
  rw [cut_at,cut_at,show idx r (j+2) = idx r j + 1 by
    unfold idx; split <;> split <;> omega,Nat.add_assoc]

namespace Frame

variable (q : Frame p n r a)
include q

lemma odd : Odd (p : ℤ) := by
  have := q.half; have := q.size; have := q.lt
  obtain ⟨k,h⟩ := q.prime.odd_of_ne_two (by omega)
  exact ⟨k,by omega⟩


lemma core : OddFrame p n r a := ⟨q.odd,q.lt,q.half,q.size,q.inc,q.roll⟩

end Frame

namespace OddFrame

variable (q : OddFrame p n r a)
include q

lemma bound {i : ℕ} (hi : i < n) : idx r i < n := by
  have := q.half; unfold idx; split <;> omega

lemma gap_roll (i : ℕ) : gap a (i+n) = gap a i := by
  unfold gap
  rw [show i+n+1=i+1+n by omega,q.roll,q.roll]; omega

lemma cut_pos (i : ℕ) : ∀ j, 0 < H (cut a r i) j :=
  fun j => weave_pos r q.inc (2*i+j)

lemma endpoints (i : ℕ) :
    cut a r i 0 = a i ∧ cut a r i 1 = a (i+r) ∧ cut a r i (n-1) = a (i+(n-1)) ∧
    cut a r i (n-2) = a (i+(r-1)) ∧ cut a r i n = a (i+r) ∧
    cut a r i (n+1) = a (i+n) := by
  have := q.size; have := q.half
  simp only [cut_at]
  repeat' apply And.intro
  all_goals apply congrArg a; unfold idx; split <;> omega

lemma span (i : ℕ) : S (cut a r i) n = S (cut a r i) 0 + p := by
  obtain ⟨a0,a1,_,_,b,c⟩ := q.endpoints i
  unfold S
  rw [b,c,q.roll,a0,a1]; omega

lemma last_idx : idx r (n-1) = n-1 := by
  have := q.size; have := q.half
  unfold idx; split <;> omega

end OddFrame

namespace Frame

variable (q : Frame p n r a)
include q

lemma bound {i : ℕ} (hi : i < n) : idx r i < n :=
  q.core.bound hi

lemma gap_roll (i : ℕ) : gap a (i+n) = gap a i :=
  q.core.gap_roll i

lemma cut_pos (i : ℕ) : ∀ j, 0 < H (cut a r i) j :=
  q.core.cut_pos i

lemma endpoints (i : ℕ) :
    cut a r i 0 = a i ∧ cut a r i 1 = a (i+r) ∧ cut a r i (n-1) = a (i+(n-1)) ∧
    cut a r i (n-2) = a (i+(r-1)) ∧ cut a r i n = a (i+r) ∧
    cut a r i (n+1) = a (i+n) :=
  q.core.endpoints i

lemma span (i : ℕ) : S (cut a r i) n = S (cut a r i) 0 + p :=
  q.core.span i

lemma last_idx : idx r (n-1) = n-1 :=
  q.core.last_idx

lemma full_gap (i : ℕ) : ∃ j < n, 2 < H (cut a r i) j := by
  have := q.size; have := q.half
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < n
    · let d := n-1-i
      have dn : d < n := by unfold d; omega
      obtain ⟨j,hj,e⟩ : ∃ j < n, idx r j = d := by
        by_cases sm : d < r
        · exact ⟨2*d, by omega, by unfold idx; split <;> omega⟩
        · exact ⟨2*(d-r)+1, by omega, by unfold idx; split <;> omega⟩
      refine ⟨j,hj,?_⟩
      rw [h_cut,e,show i+d=n-1 by unfold d; omega]
      unfold gap; rw [show n-1+1=n by omega]
      exact q.hole
    obtain ⟨j,hj,he⟩ := ih (i-n) (by omega)
    refine ⟨j,hj,?_⟩
    rw [h_cut,show i+idx r j=i-n+idx r j+n by omega,q.gap_roll,← h_cut]
    exact he

lemma no_binary (i : ℕ) (h : ∀ j < n, H (cut a r i) j = H (cut a r i) 0 ∨
    H (cut a r i) j = 2 * H (cut a r i) 0) : False := by
  let u := cut a r i
  have pos := q.cut_pos i
  have sz := q.size; have hn := q.half
  have dvd : ∀ j ≤ n, H u 0 ∣ S u j - S u 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [sdiff, add_sub_right_comm]
      apply dvd_add (ih (by omega))
      rcases h j (by omega) with e|e
      · exact ⟨1,by simpa using e⟩
      · exact ⟨2,by rw [mul_comm]; exact e⟩
  have dp := dvd n le_rfl
  change H u 0 ∣ S (cut a r i) n - S (cut a r i) 0 at dp
  rw [q.span,add_sub_cancel_left] at dp
  have g : 0 < H u 0 := pos 0
  have lt : H u 0 < p := by
    have e : S u n = S u 0 + p := q.span i
    have h1 := rise (u := u) pos (show 0+1 < n by omega)
    rw [sdiff] at h1
    omega
  have one : H u 0 = 1 := by
    have dd : (H u 0).toNat ∣ p := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg g.le]
      exact dp
    have := q.prime.eq_one_or_self_of_dvd _ dd
    omega
  obtain ⟨j,hj,large⟩ := q.full_gap i
  have eq := h j hj
  change H (cut a r i) 0 = 1 at one
  omega

end Frame

end

section

/-- Opposite end of the next cut. Only the first n+2 values matter. -/
def mirror (u : ℕ → ℤ) (n j : ℕ) :=
  if j ≤ n+1 then -u (n+1-j) else max (-u 0) (-u 1) + j

variable {u : ℕ → ℤ} {n : ℕ}

lemma mirror_at {j : ℕ} (hj : j ≤ n+1) : mirror u n j = -u (n+1-j) := if_pos hj

lemma mirror_sum {j : ℕ} (hj : j ≤ n) : S (mirror u n) j = -S u (n-j) := by
  unfold S
  rw [mirror_at (by omega), mirror_at (by omega),
    show n+1-j=n-j+1 by omega, show n+1-(j+1)=n-j by omega]
  omega

lemma mirror_gap (j : ℕ) (hj : j < n) : H (mirror u n) j = H u (n-1-j) := by
  unfold H
  rw [mirror_at (by omega), mirror_at (by omega),
    show n+1-j=n-1-j+2 by omega, show n+1-(j+2)=n-1-j by omega]
  omega

lemma mirror_pos (p : ∀ i, 0 < H u i) (n : ℕ) : ∀ i, 0 < H (mirror u n) i := by
  intro i
  by_cases h : i < n
  · rw [mirror_gap _ h]; apply p
  apply sub_pos.mpr
  rw [show mirror u n (i+2) = max (-u 0) (-u 1) + (↑(i+2 : ℕ) : ℤ)
    from if_neg (by omega)]
  by_cases e : i ≤ n+1
  · rw [mirror_at e]
    rcases (show n+1-i=0 ∨ n+1-i=1 by omega) with a|a <;> rw [a] <;> omega
  · unfold mirror; rw [if_neg e]; omega

lemma mirror_close (u : ℕ → ℤ) (hn : 1 ≤ n) :
    close (mirror u n) n = -(u 2 + u (n+1)) := by
  unfold close
  rw [mirror_at (by omega), mirror_at (by omega), show n+1-(n-1)=2 by omega, Nat.sub_zero]
  omega

lemma mirror_repair (u : ℕ → ℤ) (hn : 1 ≤ n) :
    repair (mirror u n) n = -repair u n := by
  unfold repair
  rw [mirror_at (by omega), mirror_at (by omega), show n+1-(n-1)=2 by omega,
    show n+1-2=n-1 by omega]
  omega

lemma repair_eq (u : ℕ → ℤ) (n : ℕ) : repair u n = close u n + H u 0 := by
  unfold repair close H
  rw [Nat.zero_add]
  omega

def afterCut (u : ℕ → ℤ) (n : ℕ) := u 2 + u (n+1)

lemma between (p : ∀ i, 0 < H u i) (hn : 1 ≤ n) :
    close u n < repair u n ∧ repair u n < afterCut u n := by
  have a := p 0
  have b := p (n-1)
  unfold H at a b
  rw [Nat.zero_add] at a
  rw [show n-1+2=n+1 by omega] at b
  unfold close repair afterCut
  omega

/-- The obstructions at the two ends of a step-one cut. -/
structure Pinch (u : ℕ → ℤ) (n t : ℕ) : Prop where
  nt : 2 ≤ t
  tn : t+3 ≤ n
  binary : ∀ j < n, H u j = H u 0 ∨ H u j = 2 * H u 0
  same : H u 0 = H (mirror u n) 0
  jump : H u t = 2 * H u 0
  left : Blocked u (S u t + H u 0) t
  right : Blocked (mirror u n) (S (mirror u n) (n-1-t) + H (mirror u n) 0) (n-1-t)

lemma pinch_local {t : ℕ} (p : ∀ i, 0 < H u i) (ev : n%2 = 0)
    (odd : Odd (S u n - S u 0)) (nt : 2 ≤ t) (tn : t+3 ≤ n)
    (d : S u t = close u n) (e : S u (t+1) = afterCut u n)
    (no : NoWay u n) (back : NoWay (mirror u n) n) :
    Pinch u n t := by
  let v := mirror u n
  let w := n-1-t
  have wn : w + 3 ≤ n := by unfold w; omega
  have size : n = t+w+1 := by unfold w; omega
  have q : ∀ j, 0 < H v j := mirror_pos p n
  have de : S v w = close v n := by
    unfold v
    rw [mirror_sum (by omega),mirror_close _ (by omega),show n-w=t+1 by omega,e] <;> rfl
  have ef : S v (w+1) = -close u n := by
    unfold v
    rw [mirror_sum (by omega),show n-(w+1)=t by omega,d]
  have jump : H u t = H u 0 + H v 0 := by
    have hh := sdiff u t
    rw [d,e] at hh
    unfold v
    rw [mirror_gap _ (by omega), Nat.sub_zero]
    unfold close afterCut at hh
    unfold H at hh ⊢
    rw [show n-1+2=n+1 by omega, Nat.zero_add]
    omega
  obtain ⟨lo,hi⟩ := between p (show 1 ≤ n by omega)
  have f : repair v n = -repair u n := mirror_repair _ (by omega)
  have b := blocked_of p no tn (d.trans_lt lo) (hi.trans_eq e.symm)
  have de2 : close v n = -afterCut u n := mirror_close _ (by omega)
  have c := blocked_of q back wn (by rw [de,de2,f]; omega) (by rw [ef,f]; omega)
  rw [repair_eq,← d] at b
  rw [repair_eq,← de] at c
  obtain ⟨he,hb⟩ := step_one p q ev odd size (by omega) (by omega) d de jump
    (fun j hj => mirror_gap j hj) b c
  exact ⟨nt,tn,hb,he,by omega,b,c⟩

lemma one_local {t : ℕ} (p : ∀ i, 0 < H u i) (ev : n%2 = 0)
    (odd : Odd (S u n - S u 0)) (nt : 2 ≤ t) (tn : t+3 ≤ n)
    (d : S u t = close u n) (e : S u (t+1) = afterCut u n)
    (no : NoWay u n) (back : NoWay (mirror u n) n) :
    ∀ j < n, H u j = H u 0 ∨ H u j = 2 * H u 0 :=
  (pinch_local p ev odd nt tn d e no back).binary

lemma swap_local {c : ℕ} (p : ∀ i, 0 < H u i) (no : NoWay u n)
    (hc : 2 ≤ c) (cn : c+2 ≤ n) (d : S u c = close u n)
    (lo : S u c < repair u n) (hi : repair u n < S u (c+2))
    (ne : H u 0 ≠ H u 1) : S u (c+1) = repair u n := by
  obtain ⟨j,e⟩ := swap_hit p no (by omega) (by rw [← d]; exact (rise p).monotone hc)
    (hi.trans_le ((rise p).monotone cn)) ne
  rw [← e] at lo hi
  have := (rise p).lt_iff_lt.mp lo
  have := (rise p).lt_iff_lt.mp hi
  rw [show c+1=j by omega,e]

lemma two_local {c : ℕ} (p : ∀ i, 0 < H u i) (hc : 2 ≤ c) (cn : c+4 ≤ n)
    (d : S u c = close u n) (e : S u (c+2) = afterCut u n)
    (no : NoWay u n) (back : NoWay (mirror u n) n)
    (ne : H u 0 ≠ H u 1 ∨ H u (n-1) ≠ H u (n-2)) : H u c = H u 0 := by
  obtain ⟨lo,hi⟩ := between p (show 1 ≤ n by omega)
  have hit : S u (c+1) = repair u n := by
    rcases ne with h|h
    · exact swap_local p no hc (by omega) d (d.trans_lt lo) (hi.trans_eq e.symm) h
    let j := n-(c+2)
    have jn : j+c+2 = n := by unfold j; omega
    have a : S (mirror u n) j = close (mirror u n) n := by
      rw [mirror_sum (by omega),show n-j=c+2 by omega,e,mirror_close _ (by omega)] <;> rfl
    have h' : H (mirror u n) 0 ≠ H (mirror u n) 1 := by
      rw [mirror_gap _ (by omega), mirror_gap _ (by omega),Nat.sub_zero,show n-1-1=n-2 by omega]
      exact h
    have eq := swap_local (mirror_pos p n) back (by omega : 2 ≤ j) (by omega) a
      (by rw [mirror_sum (by omega),show n-j=c+2 by omega,e,mirror_repair _ (by omega)]; omega)
      (by rw [mirror_sum (by omega),show n-(j+2)=c by omega,d,mirror_repair _ (by omega)]; omega) h'
    rw [mirror_sum (by omega),show n-(j+1)=c+1 by omega,mirror_repair _ (by omega)] at eq
    exact neg_injective eq
  rw [sdiff, d, repair_eq] at hit
  exact add_left_cancel hit

end

section

open Finset

namespace OddFrame

variable {a : ℕ → ℤ} {p n r : ℕ} (q : OddFrame p n r a)
include q

lemma shift_sum (d : ℕ) :
    ∑ i ∈ range n, a (i+d) = ∑ i ∈ range n, a i + (d : ℤ)*p := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e := sum_range_sub (fun i => a (i+d)) n
    simp only [show ∀ i, i+1+d=i+(d+1) by intro; omega,
      zero_add,show n+d=d+n by omega,q.roll, sum_sub_distrib] at e
    push_cast
    rw [add_mul,one_mul]
    omega

lemma center {c : ℕ} (d : ∀ i, S (cut a r i) c = a i + a (i+(n-1))) :
    c = r-1 := by
  have e : ∑ i ∈ range n, S (cut a r i) c = ∑ i ∈ range n, (a i + a (i+(n-1))) :=
    sum_congr rfl fun i _ => d i
  simp only [S,cut_at,sum_add_distrib,q.shift_sum] at e
  have id : (idx r c : ℤ) + (idx r (c+1) : ℤ) = ((n-1 : ℕ) : ℤ) := by
    apply mul_right_cancel₀ (show (p : ℤ) ≠ 0 by have := q.lt; omega)
    rw [add_mul]
    omega
  have := q.half; have := q.size
  unfold idx at id
  split at id <;> split at id <;> omega

end OddFrame

namespace Frame

variable {a : ℕ → ℤ} {p n r : ℕ} (q : Frame p n r a)
include q

lemma shift_sum (d : ℕ) :
    ∑ i ∈ range n, a (i+d) = ∑ i ∈ range n, a i + (d : ℤ)*p :=
  q.core.shift_sum d

lemma aperiodic {d : ℕ} (hd : 0 < d) (dn : d < n)
    (period : ∀ i, gap a (i+d) = gap a i) : False := by
  have blocks : ∀ i, a (i+d) = a i + (a d-a 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e := period i
      unfold gap at e
      rw [show i.succ+d=i+d+1 by omega]
      omega
  have e := q.shift_sum d
  simp only [blocks, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at e
  have dvd : (p : ℤ) ∣ (n : ℤ)*(a d-a 0) :=
    ⟨d, by rw [mul_comm (p : ℤ)]; omega⟩
  have pr : Prime (p : ℤ) := by
    rw [Int.prime_iff_natAbs_prime,Int.natAbs_natCast]
    exact q.prime
  rcases pr.dvd_or_dvd dvd with h|h
  · have := Nat.le_of_dvd (by omega : 0 < n) (Int.natCast_dvd_natCast.mp h)
    exact (not_le_of_gt q.lt) this
  · have := Int.le_of_dvd (sub_pos.mpr (q.inc hd)) h
    have := q.inc dn
    have e0 := q.roll 0
    rw [zero_add] at e0
    omega

lemma center {c : ℕ} (d : ∀ i, S (cut a r i) c = a i + a (i+(n-1))) :
    c = r-1 :=
  q.core.center d

def arc (a : ℕ → ℤ) (r i : ℕ) := a (i+r) - a i

end Frame

open SunEvenPrime.Frame (arc)

namespace OddFrame

variable {a : ℕ → ℤ} {p n r : ℕ} (q : OddFrame p n r a)
include q

lemma opposite (i : ℕ) : arc a r (i+r) = p - arc a r i := by
  unfold arc
  rw [show i+r+r=i+n by have := q.half; omega,q.roll]; omega

lemma no_half {x : ℤ} (e : x+x = p) : False := by
  obtain ⟨k,h⟩ := q.odd
  omega

lemma arc_four {s : ℕ} (even : r = 2*s)
    (d : ∀ i, S (cut a r i) (r-1) = a i + a (i+(n-1))) :
    ∀ i, arc a r (i+4) = arc a r i := by
  have hn := q.half; have hr := q.size
  have eq (i : ℕ) : a (i+(3*s-1)) + a (i+s) = a i + a (i+(n-1)) := by
    have e := d i
    unfold S at e
    rw [cut_at,cut_at,show idx r (r-1)=3*s-1 by unfold idx; split <;> omega,
        show idx r (r-1+1)=s by unfold idx; split <;> omega] at e
    exact e
  have t (i : ℕ) : arc a s (i+(s+1)) = arc a s i := by
    have e := eq (i+(s+1))
    rw [show i+(s+1)+(3*s-1)=i+n by omega,
        show i+(s+1)+(n-1)=i+s+n by omega, q.roll, q.roll] at e
    unfold arc; omega
  have four (i : ℕ) : arc a s (i+4) = arc a s i := by
    have e : arc a s (i+(s+1)+(s+1)+(s+1)+(s+1)) = arc a s i := by
      rw [t,t,t,t]
    rw [show i+(s+1)+(s+1)+(s+1)+(s+1)=i+4+n by omega] at e
    unfold arc at e ⊢
    rw [show i+4+n+s=i+4+s+n by omega,q.roll,q.roll] at e
    omega
  intro i
  have x := four i
  have y := four (i+s)
  unfold arc at x y ⊢
  rw [show i+s+4=i+4+s by omega,show i+4+s+s=i+4+r by omega,
      show i+s+s=i+r by omega] at y
  omega

lemma unequal (d : ∀ i, S (cut a r i) (r-1) = a i + a (i+(n-1))) (i : ℕ) :
    gap a i ≠ gap a (i+r) ∨ gap a (i+(n-1)) ≠ gap a (i+(r-1)) := by
  by_contra! h
  have hn := q.half; have hr := q.size
  have before : arc a r (i+(n-1)) = arc a r i := by
    have hh := h.2
    unfold gap at hh
    rw [show i+(n-1)+1=i+n by omega,show i+(r-1)+1=i+r by omega,q.roll] at hh
    unfold arc
    rw [show i+(n-1)+r=i+(r-1)+n by omega,q.roll]
    omega
  have after : arc a r (i+1) = arc a r i := by
    have hh := h.1
    unfold gap at hh
    unfold arc
    rw [show i+1+r=i+r+1 by omega]
    omega
  by_cases he : r%2 = 0
  · have four := q.arc_four (s := r/2) (by omega) d
    have same : ∀ x k, arc a r (x+4*k) = arc a r x := by
      intro x k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show x+4*(k+1)=x+4*k+4 by omega,four,ih]
    by_cases hz : r%4 = 0
    · have e := q.opposite i
      rw [show i+r=i+4*(r/4) by omega,same] at e
      exact q.no_half (x := arc a r i) (by omega)
    · have e := q.opposite (i+(n-1))
      rw [show i+(n-1)+r=i+1+4*((n+r-2)/4) by omega,same,before,after] at e
      exact q.no_half (x := arc a r i) (by omega)
  · have key (j : ℕ) : a (j+r) + a (j+r+(n-1)) = a j + a (j+(n-1)) + p := by
      rw [← d (j+r),← d j]
      unfold S
      simp only [cut_at]
      have shift : idx r (r-1+1) = idx r (r-1)+r := by unfold idx; split <;> split <;> omega
      rw [shift,show j+r+(idx r (r-1)+r) = j+idx r (r-1)+n by omega,q.roll,
        show j+r+idx r (r-1)=j+(idx r (r-1)+r) by omega]
      omega
    have e := key i
    rw [show i+r+(n-1)=i+(n-1)+r by omega] at e
    apply q.no_half (x := arc a r i)
    unfold arc at before ⊢
    omega

end OddFrame

namespace Frame

variable {a : ℕ → ℤ} {p n r : ℕ} (q : Frame p n r a)
include q

lemma opposite (i : ℕ) : arc a r (i+r) = p - arc a r i :=
  q.core.opposite i

lemma no_half {x : ℤ} (e : x+x = p) : False :=
  q.core.no_half e

lemma arc_four {s : ℕ} (even : r = 2*s)
    (d : ∀ i, S (cut a r i) (r-1) = a i + a (i+(n-1))) :
    ∀ i, arc a r (i+4) = arc a r i :=
  q.core.arc_four even d

lemma unequal (d : ∀ i, S (cut a r i) (r-1) = a i + a (i+(n-1))) (i : ℕ) :
    gap a i ≠ gap a (i+r) ∨ gap a (i+(n-1)) ≠ gap a (i+(r-1)) :=
  q.core.unequal d i

end Frame

end

section

variable {a : ℕ → ℤ} {p n r : ℕ}

namespace OddFrame

variable (q : OddFrame p n r a)
include q

lemma close_val (i : ℕ) : close (cut a r i) n = a i + a (i+(n-1)) := by
  obtain ⟨a0,_,last,_⟩ := q.endpoints i
  rw [close,a0,last]

lemma close_next (i : ℕ) :
    close (cut a r (i+1)) n = afterCut (cut a r i) n := by
  obtain ⟨_,_,_,_,_,e⟩ := q.endpoints i
  rw [q.close_val,afterCut,e,cut_at,show idx r 2=1 by simp [idx],
    show i+1+(n-1)=i+n by have := q.half; have := q.size; omega]

lemma close_bounds (i : ℕ) :
    S (cut a r i) 0 < close (cut a r i) n ∧
    close (cut a r i) n < S (cut a r i) (n-2) := by
  obtain ⟨a0,a1,last,b,_⟩ := q.endpoints i
  have := q.half; have := q.size
  unfold S close
  rw [a0,a1,last,b,show n-2+1=n-1 by omega,last]
  exact ⟨add_lt_add_right (q.inc (by omega)) _, add_lt_add_left (q.inc (by omega)) _⟩

lemma pinch (i t : ℕ) (ht : 0 < t) (tn : t < n-2)
    (d : S (cut a r i) t = close (cut a r i) n)
    (e : S (cut a r (i+1)) (t-1) = close (cut a r (i+1)) n)
    (no : NoWay (cut a r i) n) (back : NoWay (mirror (cut a r i) n) n) :
    Pinch (cut a r i) n t := by
  have ht2 : 2 ≤ t := by
    by_contra! h
    rw [show t-1=0 by omega] at e
    exact ((q.close_bounds (i+1)).1.ne e)
  rw [q.close_next,cut_sum,show 2*(i+1)+(t-1)=2*i+(t+1) by omega,← cut_sum] at e
  have odd : Odd (S (cut a r i) n - S (cut a r i) 0) := by
    rw [q.span,add_sub_cancel_left]
    exact q.odd
  exact pinch_local (q.cut_pos i) (by have := q.half; omega) odd ht2 (by omega) d e no back

lemma fixed (d : ∀ i, S (cut a r i) (r-1) = close (cut a r i) n)
    (bad : ∀ i, NoWay (cut a r i) n ∧ NoWay (mirror (cut a r i) n) n) :
    ∀ i, gap a (i + idx r (r-1)) = gap a i := by
  have hn := q.half; have hr := q.size
  by_cases h : r = 2
  · rw [show idx r (r-1)=r by subst r; rfl]
    intro i
    have e := d i
    rw [q.close_val,S,cut_at,cut_at,
      show idx r (r-1)=r by subst r; rfl,
      show idx r (r-1+1)=1 by subst r; rfl,show i+(n-1)=i+r+1 by omega] at e
    unfold gap; omega
  have dd (i : ℕ) : S (cut a r i) (r-1) = a i + a (i+(n-1)) :=
    (d i).trans (q.close_val i)
  intro i
  have e := d (i+1)
  rw [q.close_next,cut_sum,show 2*(i+1)+(r-1)=2*i+(r-1+2) by omega,← cut_sum] at e
  have ne : H (cut a r i) 0 ≠ H (cut a r i) 1 ∨
      H (cut a r i) (n-1) ≠ H (cut a r i) (n-2) := by
    simp only [h_cut,q.last_idx,show idx r (n-2)=r-1 by unfold idx; split <;> omega,
      show idx r 0=0 by rfl,show idx r 1=r by simp [idx],Nat.add_zero]
    exact q.unequal dd i
  have eq := two_local (q.cut_pos i) (by omega) (by omega) (d i) e
    (bad i).1 (bad i).2 ne
  simpa only [h_cut,show idx r 0=0 by rfl,Nat.add_zero] using eq

lemma dichotomy (bad : ∀ i, NoWay (cut a r i) n ∧ NoWay (mirror (cut a r i) n) n) :
    (∀ i, gap a (i + idx r (r-1)) = gap a i) ∨ ∃ i t, Pinch (cut a r i) n t := by
  by_cases pin : ∃ i t, Pinch (cut a r i) n t
  · exact Or.inr pin
  left
  have hn := q.half; have hr := q.size
  choose t pos lt eq using fun i => plain_hit (q.cut_pos i) (bad i).1 (by omega)
    (q.close_bounds i).1 (q.close_bounds i).2
  have inc : Monotone t := by
    apply monotone_nat_of_le_succ
    intro i
    have step : 2*i+t i < 2*(i+1)+t (i+1) := by
      apply (rise (weave_pos r q.inc)).lt_iff_lt.mp
      rw [← cut_sum,← cut_sum,eq,eq,q.close_next]
      have h := between (q.cut_pos i) (show 1 ≤ n by omega)
      exact h.1.trans h.2
    by_contra ng
    exact pin ⟨i,t i,q.pinch i (t i) (pos i) (lt i) (eq i)
      (by rw [show t i-1=t (i+1) by omega]; exact eq _) (bad i).1 (bad i).2⟩
  have per (i : ℕ) : t (i+n) = t i := by
    apply (rise (q.cut_pos (i+n))).injective
    rw [eq]
    have e := eq i
    rw [q.close_val,S,cut_at,cut_at] at e
    rw [q.close_val,S,cut_at,cut_at]
    simp only [show ∀ x, i+n+x=i+x+n by intro; omega,q.roll]
    omega
  have const : ∀ i, t i = t 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases he : i ≤ n
      · have u := inc he
        have v := inc (Nat.zero_le i)
        have z := per 0
        rw [zero_add] at z
        omega
      rw [← show i-n+n=i by omega,per,ih _ (by omega)]
  have all (i : ℕ) : S (cut a r i) (t 0) = close (cut a r i) n := by
    rw [← const i,eq]
  have c := q.center (c := t 0) (fun i => (all i).trans (q.close_val i))
  rw [c] at all
  exact q.fixed all bad

end OddFrame

namespace Frame

variable (q : Frame p n r a)
include q

lemma close_val (i : ℕ) : close (cut a r i) n = a i + a (i+(n-1)) :=
  q.core.close_val i

lemma close_next (i : ℕ) :
    close (cut a r (i+1)) n = afterCut (cut a r i) n :=
  q.core.close_next i

lemma close_bounds (i : ℕ) :
    S (cut a r i) 0 < close (cut a r i) n ∧
    close (cut a r i) n < S (cut a r i) (n-2) :=
  q.core.close_bounds i

lemma no_step_one (i t : ℕ) (ht : 0 < t) (tn : t < n-2)
    (d : S (cut a r i) t = close (cut a r i) n)
    (e : S (cut a r (i+1)) (t-1) = close (cut a r (i+1)) n)
    (no : NoWay (cut a r i) n) (back : NoWay (mirror (cut a r i) n) n) : False :=
  q.no_binary i (q.core.pinch i t ht tn d e no back).binary

lemma fixed (d : ∀ i, S (cut a r i) (r-1) = close (cut a r i) n)
    (bad : ∀ i, NoWay (cut a r i) n ∧ NoWay (mirror (cut a r i) n) n) : False := by
  have hn := q.half; have hr := q.size
  apply q.aperiodic (d := idx r (r-1)) (by unfold idx; split <;> omega)
    (q.bound (by omega))
  exact q.core.fixed d bad

lemma impossible (bad : ∀ i, NoWay (cut a r i) n ∧ NoWay (mirror (cut a r i) n) n) :
    False := by
  have hn := q.half; have hr := q.size
  rcases q.core.dichotomy bad with h|⟨i,t,h⟩
  · exact q.aperiodic (d := idx r (r-1)) (by unfold idx; split <;> omega) (q.bound (by omega)) h
  · exact q.no_binary i h.binary

end Frame

end

section

variable {p n r : ℕ} {a : ℕ → ℤ}

private lemma index_inj (hr : 2 ≤ r) (hn : n=2*r)
    {i j : ℕ} (hi : i < n) (hj : j < n) (eq : idx r i = idx r j) : i = j := by
  unfold idx at eq
  split at eq <;> split at eq <;> omega

lemma OddFrame.bad (q : OddFrame p n r a) {A : Finset (ZMod p)} (card : A.card = n)
    (base : ∀ i < n, (a i : ZMod p) ∈ A) (ng : ¬ HasCycle A) :
    ∀ i, NoWay (cut a r i) n ∧ NoWay (mirror (cut a r i) n) n := by
  have hn := q.half; have hr := q.size
  have mem : ∀ i, (a i : ZMod p) ∈ A := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < n
      · exact base i h
      rw [← show i-n+n=i by omega,q.roll]
      simpa using ih (i-n) (by omega)
  have uniq (i j k : ℕ) (hj : j < n) (hk : k < n)
      (e : (cut a r i j : ZMod p) = cut a r i k) : j = k := by
    have bd (l : ℕ) (hl : l < n) : a i ≤ cut a r i l ∧ cut a r i l < a i + p := by
      rw [cut_at, ← q.roll]
      exact ⟨q.inc.monotone (by omega), q.inc (by have := q.bound hl; omega)⟩
    have z := short_inj (bd _ hj).1 (bd _ hj).2 (bd _ hk).1 (bd _ hk).2 e
    rw [cut_at,cut_at] at z
    exact index_inj hr hn hj hk (Nat.add_left_cancel (q.inc.injective z))
  intro i
  constructor
  · apply noWay_of ng card (by omega) (fun z => z)
    · intro a b c d h
      simpa only [Int.cast_add] using h
    · intro j _
      rw [cut_at]
      exact mem _
    · exact fun j hj k hk => uniq i j k hj hk
    · exact q.span i
  · have rev (j : ℕ) (hj : j < n) :
        mirror (cut a r i) n j = -cut a r (i+1) (n-1-j) := by
      rw [mirror_at (by omega),cut,cut,show 2*i+(n+1-j)=2*(i+1)+(n-1-j) by omega]
    apply noWay_of ng card (by omega) (fun z => -(z : ZMod p))
    · intro a b c d h
      simpa only [Int.cast_add,← neg_add,neg_inj] using h
    · intro j hj
      rw [rev j hj, Int.cast_neg,neg_neg,cut_at]
      exact mem _
    · intro j hj k hk e
      rw [rev j hj,rev k hk,Int.cast_neg,Int.cast_neg,neg_neg,neg_neg] at e
      have := uniq (i+1) (n-1-j) (n-1-k) (by omega) (by omega) e
      omega
    · rw [mirror_sum (by omega),mirror_sum (by omega), Nat.sub_self,Nat.sub_zero,q.span]
      omega

lemma Frame.conclude (q : Frame p n r a) {A : Finset (ZMod p)} (card : A.card = n)
    (base : ∀ i < n, (a i : ZMod p) ∈ A) : HasCycle A := by
  by_contra ng
  exact q.impossible (q.core.bad card base ng)

private def lifts (b : ℕ → ℤ) (p n : ℕ) (hn : 0 < n) (i : ℕ) : ℤ :=
  if i < n then b i else lifts b p n hn (i-n) + p
termination_by i
decreasing_by omega

lemma sorted_lifts [NeZero p] (A : Finset (ZMod p)) (card : A.card = 2*r)
    (hr : 2 ≤ r) (lt : 2*r < p) (odd : Odd (p : ℤ)) {z : ℕ}
    (low : ∀ x ∈ A, z ≤ (x : ZMod p).val) :
    ∃ a : ℕ → ℤ, OddFrame p (2*r) r a ∧ (∀ i < 2*r, (a i : ZMod p) ∈ A) ∧
      (z : ℤ) < a (2*r) - a (2*r-1) := by
  classical
  let n := 2*r
  have hn : 0 < n := by unfold n; omega
  let : LinearOrder A := LinearOrder.lift' (fun z : A => z.val.val)
    (fun _ _ h => Subtype.ext (ZMod.val_injective p h))
  let e := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans card)
  let b := fun i : ℕ => if hi : i < n then ((e ⟨i,hi⟩).val.val : ℤ) else 0
  let a := lifts b p n hn
  have val (i : ℕ) (hi : i < n) : a i = ((e ⟨i,hi⟩).val.val : ℤ) := by
    unfold a
    rw [lifts,if_pos hi]
    exact dif_pos hi
  have range (i : ℕ) (hi : i < n) : (z : ℤ) ≤ a i ∧ a i < p := by
    rw [val i hi]
    let x := (e ⟨i,hi⟩).val
    have mem : x ∈ A := (e ⟨i,hi⟩).property
    exact ⟨Int.ofNat_le.mpr (low _ mem),Int.ofNat_lt.mpr x.val_lt⟩
  have roll (i : ℕ) : a (i+n) = a i + p := by
    unfold a
    rw [lifts,if_neg (by omega),Nat.add_sub_cancel]
  have hole : (z : ℤ) < a n - a (n-1) := by
    have := range 0 hn
    have := range (n-1) (by omega)
    have h := roll 0
    rw [zero_add] at h
    omega
  have inc : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i+1 < n
      · rw [val i (lt_trans (Nat.lt_succ_self i) h),val (i+1) h]
        have he : (e ⟨i,lt_trans (Nat.lt_succ_self i) h⟩).val.val < (e ⟨i+1,h⟩).val.val :=
          e.strictMono (show (⟨i,lt_trans (Nat.lt_succ_self i) h⟩ : Fin n) < ⟨i+1,h⟩ from Nat.lt_succ_self _)
        exact_mod_cast he
      by_cases eq : i = n-1
      · rw [eq,show n-1+1=n by omega]; omega
      have z := ih (i-n) (by omega)
      rw [show i+1=(i-n+1)+n by omega,roll]
      have y := roll (i-n)
      rw [show i-n+n=i by omega] at y
      omega
  refine ⟨a,⟨odd,lt,rfl,hr,inc,roll⟩,?_,hole⟩
  intro i hi
  rw [val _ hi,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (e ⟨i,hi⟩).property

private lemma with_holes [hp : Fact p.Prime] (A : Finset (ZMod p)) (card : A.card = 2*r)
    (hr : 2 ≤ r) (lt : 2*r < p) (h0 : 0 ∉ A) (h1 : 1 ∉ A) : HasCycle A := by
  have low : ∀ x ∈ A, 2 ≤ (x : ZMod p).val := by
    intro x mem
    have ne0 : x.val ≠ 0 := by
      intro hx
      have eq := ZMod.natCast_zmod_val x
      rw [hx,Nat.cast_zero] at eq
      exact h0 (eq.symm ▸ mem)
    have ne1 : x.val ≠ 1 := by
      intro hx
      have eq := ZMod.natCast_zmod_val x
      rw [hx,Nat.cast_one] at eq
      exact h1 (eq.symm ▸ mem)
    omega
  have odd : Odd (p : ℤ) := by
    obtain ⟨k,h⟩ := hp.out.odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  obtain ⟨a,q,base,hole⟩ := sorted_lifts A card hr lt odd low
  have f : Frame p (2*r) r a := ⟨hp.out, lt, rfl, hr, q.inc, q.roll, hole⟩
  exact f.conclude card base

/-- Cover a single deletion by the nonzero powers, translated. -/
private lemma one_hole [hp : Fact p.Prime] (A : Finset (ZMod p))
    (size : 2 < A.card) (card : A.card = p-1) (c : ZMod p) (hc : c ∉ A) : HasCycle A := by
  obtain ⟨b,hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units,← card] at hb
  let v (i : ℕ) := (b : ZMod p)^i
  have units (i : ℕ) : v i = ((b^i : (ZMod p)ˣ) : ZMod p) := by simp [v]
  have close : v A.card = 1 := by rw [units,← hb,pow_orderOf_eq_one,Units.val_one]
  have inj (i : ℕ) (hi : i < A.card) (j : ℕ) (hj : j < A.card) (e : v i = v j) : i = j := by
    rw [units,units] at e
    exact pow_injOn_Iio_orderOf (x := b) (show i < orderOf b by omega)
      (show j < orderOf b by omega) (Units.ext e)
  have nz : 1 + (b : ZMod p) ≠ 0 := by
    intro h
    have e : (b : ZMod p) = -1 := by linear_combination h
    have bad : v 2 = v 0 := by simp [v,e]
    exact (by have := inj 2 size 0 (by omega) bad; omega)
  have full : insert c A = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hc, Finset.card_univ,ZMod.card]
    omega
  refine ⟨size,fun i => v i + c,enumerate rfl _ ?_ ?_,by simp [close,show v 0 = 1 by simp [v]],?_⟩
  · intro i _
    have mem : v i + c ∈ insert c A := by rw [full]; simp
    rcases Finset.mem_insert.mp mem with e|h
    · have h : v i = 0 := add_right_cancel (e.trans (zero_add c).symm)
      rw [units] at h
      exact ((b^i).ne_zero h).elim
    · exact h
  · exact fun i hi j hj e => inj i hi j hj (add_right_cancel e)
  · intro i hi j hj e
    change v i + c + (v (i+1)+c) = v j + c + (v (j+1)+c) at e
    apply inj i hi j hj
    apply mul_right_cancel₀ nz
    unfold v at e ⊢
    simp only [pow_succ] at e
    linear_combination e

private lemma scaled [hp : Fact p.Prime] (A : Finset (ZMod p)) (card : A.card = 2*r)
    (hr : 2 ≤ r) (lt : 2*r < p)
    {x y : ZMod p} (hx : x ∉ A) (hy : y ∉ A) (ne : x ≠ y) : HasCycle A := by
  let f (z : ZMod p) := (z-x)/(y-x)
  let g (z : ZMod p) := z*(y-x)+x
  have nz := sub_ne_zero.mpr ne.symm
  have gf (z : ZMod p) : g (f z) = z := by
    unfold g f
    rw [div_mul_cancel₀ _ nz,sub_add_cancel]
  let B := A.image f
  have cb : B.card = A.card := Finset.card_image_of_injective A (Function.LeftInverse.injective gf)
  have h0 : 0 ∉ B := by
    intro h
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp h
    have eq : z = x := by rw [← gf z,e]; simp [g]
    exact hx (eq ▸ hz)
  have h1 : 1 ∉ B := by
    intro h
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp h
    have eq : z = y := by rw [← gf z,e]; simp [g]
    exact hy (eq ▸ hz)
  have hi : Function.Injective g := fun _ _ e => mul_right_cancel₀ nz (add_right_cancel e)
  have bj : Set.BijOn g (↑B : Set (ZMod p)) (↑A : Set (ZMod p)) := by
    refine ⟨?_,hi.injOn,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      rw [gf]
      exact hw
    · intro z hz
      exact ⟨f z,Finset.mem_image_of_mem f hz,gf z⟩
  have hit := with_holes B (cb.trans card) hr lt h0 h1
  unfold HasCycle at hit
  rw [cb] at hit
  obtain ⟨s,v,hv,hc,he⟩ := hit
  refine ⟨s,g ∘ v,bj.comp hv,congrArg g hc,?_⟩
  intro i hi' j hj e
  apply he hi' hj
  change v i + v (i+1) = v j + v (j+1)
  apply mul_right_cancel₀ nz
  simp only [Function.comp_apply,g] at e
  linear_combination e

/-- Sun 21.130 for every subset of every prime cyclic group.
The last edge in `HasCycle` uses position A.card, which repeats position 0. -/
theorem prime_cyclic [hp : Fact p.Prime] (A : Finset (ZMod p)) (size : 2 < A.card) :
    HasCycle A := by
  by_cases odd : Odd A.card
  · exact cyclic_odd A size odd
  obtain ⟨r,card⟩ := Nat.even_or_odd A.card |>.resolve_right odd
  rw [← two_mul] at card
  have le : A.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ A
  have po := hp.out.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := po
  have compl : (Aᶜ).card = p - A.card := by rw [Finset.card_compl,ZMod.card]
  by_cases h : A.card = p-1
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (Aᶜ).card by omega)
    exact one_hole A size h x (Finset.mem_compl.mp hx)
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < (Aᶜ).card by omega)
  exact scaled A card (by omega) (by omega) (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy) ne

end

section

/-- The order also lifts through any additive homomorphism separating the subset. -/
theorem of_projection {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    (A : Finset G) (f : G →+ ZMod p) (size : 2 < A.card)
    (inj : Set.InjOn f (↑A : Set G)) : HasCycle A := by
  let B := A.image f
  have card : B.card = A.card := Finset.card_image_of_injOn inj
  have right : ∀ z : ZMod p, ∃ x : G, z ∈ B → x ∈ A ∧ f x = z := by
    intro z
    by_cases h : z ∈ B
    · obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
      exact ⟨x, fun _ => ⟨hx,e⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose g hg using right
  have bj : Set.BijOn g (↑B : Set (ZMod p)) (↑A : Set G) := by
    refine ⟨fun z hz => (hg z hz).1,?_,?_⟩
    · intro z hz w hw e
      exact (hg _ hz).2.symm.trans ((congrArg f e).trans (hg _ hw).2)
    · intro x hx
      have h : f x ∈ B := Finset.mem_image_of_mem f hx
      exact ⟨f x,h,inj (hg _ h).1 hx (hg _ h).2⟩
  have h := prime_cyclic B (by omega)
  unfold HasCycle at h
  rw [card] at h
  obtain ⟨_,v,hv,hc,he⟩ := h
  have eq (i : ℕ) (hi : i ≤ A.card) : f (g (v i)) = v i := by
    rcases hi.eq_or_lt with ei|lt
    · rw [ei,hc]
      exact (hg _ (hv.mapsTo (show 0 < A.card by omega))).2
    exact (hg _ (hv.mapsTo lt)).2
  refine ⟨size,g ∘ v,bj.comp hv,congrArg g hc,?_⟩
  intro i hi j hj e
  apply he hi hj
  change i < A.card at hi
  change j < A.card at hj
  have k := congrArg f e
  simp only [Function.comp_apply,map_add,eq i hi.le,eq (i+1) hi,eq j hj.le,eq (j+1) hj] at k
  exact k

end

end SunEvenPrime
