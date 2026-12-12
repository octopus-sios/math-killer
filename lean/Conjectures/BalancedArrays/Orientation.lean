import Conjectures.BalancedArrays.Star

/-! Orientation comparison via eliminating one vertex of positive displacement. -/
namespace BalancedArrays.Orient
noncomputable section
open Function
variable {V : Type} [DecidableEq V]

def box (b : V → ℕ) (x : V → ℤ) : ℕ :=
  open Classical in if ∀ i, - (b i : ℤ) ≤ x i ∧ x i ≤ b i then 1 else 0

def T (G : List (V × V)) (b : V → ℕ) := walk G (box b)

def fan (v : V) (L : List V) := L.map (fun a => (a,v))

theorem edge_comm (G : List (V × V)) (f : (V → ℤ) → ℕ) (a b : V) (x) :
    walk ((a,b)::G) f x = walk G (walk [(a,b)] f) x := by
  induction G generalizing x with
  | nil => rfl
  | cons c G ih =>
    rcases c with ⟨c,d⟩
    rw [walk, walk, walk, walk, ← ih, ← ih, walk, walk]
    rw [show x+e a-e b+e c-e d = x+e c-e d+e a-e b by abel,
      show x+e a-e b+e d-e c = x+e d-e c+e a-e b by abel,
      show x+e b-e a+e c-e d = x+e c-e d+e b-e a by abel,
      show x+e b-e a+e d-e c = x+e d-e c+e b-e a by abel]
    omega

def Away (v : V) (G : List (V × V)) : Prop :=
  ∀ a b, (a,b) ∈ G → e a v = e b v

theorem separate (v : V) (G : List (V × V)) :
    ∃ (L : List V) (H : List (V × V)), v ∉ L ∧ Away v H ∧
      L.length + H.length = G.length ∧
      ∀ f x, walk G f x = walk (fan v L) (walk H f) x := by
  induction G with
  | nil => exact ⟨[], [], by simp, by simp [Away], rfl, fun _ _ => rfl⟩
  | cons a G ih =>
    rcases a with ⟨a,b⟩
    obtain ⟨L,H,hL,hH,hlen,h⟩ := ih
    by_cases hab : e a v = e b v
    · refine ⟨L,(a,b)::H,hL,?_,by simp; omega,?_⟩
      · intro i j hij
        rcases List.mem_cons.mp hij with he|he
        · cases he; exact hab
        exact hH i j he
      · intro f x
        rw [edge_comm, h, show walk ((a,b)::H) f = walk H (walk [(a,b)] f)
          from funext (edge_comm H f a b)]
    simp only [e] at hab
    split at hab
    · rename_i ha
      subst a
      have hb : v ≠ b := by intro h'; simp [h'] at hab
      refine ⟨b::L,H,by simp [hb,hL],hH,by simp; omega,?_⟩
      intro f x
      simp only [walk, h, fan, List.map_cons]
      omega
    · rename_i ha
      have hb : v = b := by by_contra hn; simp [hn] at hab
      subst b
      refine ⟨a::L,H,by simp [ha,hL],hH,by simp; omega,?_⟩
      intro f x
      simp only [walk, h, fan, List.map_cons]

theorem outside {v : V} {H} (h : Away v H) {b : V → ℕ} (hb : b v = 0)
    (x : V → ℤ) (hx : x v ≠ 0) : T H b x = 0 := by
  unfold T
  induction H generalizing x with
  | nil =>
    classical
    simp only [walk, box]
    rw [ite_eq_right]
    exact fun hn => by have := hn v; omega
  | cons a H ih =>
    rcases a with ⟨a,c⟩
    have he := h a c (by simp)
    have h' : Away v H := fun i j hij => h i j (by simp [hij])
    rw [walk, ih h' _ (by simp [he, hx]), ih h' _ (by simp [he, hx]), add_zero]

theorem fan_star (v : V) (L : List V) (hL : v ∉ L) (f : (V → ℤ) → ℕ)
    (hf : ∀ x : V → ℤ, x v ≠ 0 → f x = 0) (x : V → ℤ) :
    walk (fan v L) f x = star L (x v) f (update x v 0) := by
  induction L generalizing x with
  | nil =>
    by_cases hx : x v = 0
    · simp [star, fan, walk, hx, show update x v 0 = x by rw [← hx, update_eq_self]]
    simp [star, fan, walk, hx, hf x hx]
  | cons a L ih =>
    have ⟨ha,hL'⟩ : v ≠ a ∧ v ∉ L := by simpa using hL
    have h₁ : update (x+e a-e v) v 0 = update x v 0 + e a := by
      ext i
      by_cases hi : i = v <;> simp [hi, e, ha]
    have h₂ : update (x+e v-e a) v 0 = update x v 0 - e a := by
      ext i
      by_cases hi : i = v <;> simp [hi, e, ha]
    change walk ((a,v)::fan v L) f x = _
    rw [walk, ih hL', ih hL', h₁, h₂, star]
    simp [e,ha]

theorem saturated (G : List (V × V)) (b : V → ℕ) (x y : V → ℤ)
    (hc : Closer x y) (v : V) (hv : 0 < x v) (hb : b v = 0)
    (ih : ∀ H : List (V × V), H.length < G.length →
      ∀ u w, Closer u w → T H b u ≤ T H b w) : T G b x ≤ T G b y := by
  obtain ⟨L,H,hL,hH,hlen,he⟩ := separate v G
  unfold T
  rw [he, he, fan_star v L hL (walk H (box b)) (outside hH hb), fan_star v L hL (walk H (box b)) (outside hH hb)]
  by_cases hn : star L (x v) (walk H (box b)) (update x v 0) = 0
  · rw [hn]; exact Nat.zero_le _
  obtain ⟨p,m,hpm,ht⟩ := support hn
  have hh := hc v
  obtain ⟨r,s,hrs,hu⟩ : ∃ r s : ℕ, L.length = r+s ∧ y v = (r:ℤ)-s := by
    refine ⟨((L.length + y v)/2 : ℤ).toNat, ((L.length - y v)/2 : ℤ).toNat, ?_, ?_⟩ <;> omega
  have hr : r ≤ p := by omega
  have hs : s ≤ p := by omega
  have hc' : Closer (update x v 0) (update y v 0) := by
    intro i
    by_cases hi : i = v <;> simp [hi, hc i]
  rw [ht,hu]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos s))
  refine le_trans (Nat.mul_le_mul_right _ (fact_le (hpm.symm.trans hrs) hr hs)) ?_
  apply star_factorial _ _ _ _ _ _ hpm hrs hr hs _ _ _ hc'
  intro K hk u w h
  have hlt : (K ++ H).length < G.length := by rw [List.length_append]; omega
  simpa only [T, walk_append] using ih (K ++ H) hlt u w h


def shift (x : V → ℤ) (v : V) (t : ℤ) := update x v (x v + t)

theorem shift_edges (x : V → ℤ) (v : V) (t : ℤ) (a c : V) :
    shift (x+e a-e c) v t = shift x v t + e a - e c := by
  ext i
  by_cases hi : i = v <;> simp [shift, hi]
  ring

theorem split_T (G : List (V × V)) (b : V → ℕ) (x : V → ℤ) (v : V)
    (hb : 0 < b v) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    T G b x =
    T G (update b v (b v - 1)) (shift x v (-s)) +
    T G (update b v 0) (shift x v (s * b v)) +
    T G (update b v 0) (shift x v (s * (b v - 1 : ℤ))) := by
  classical
  unfold T
  induction G generalizing x with
  | cons a G ih =>
    rcases a with ⟨a,c⟩
    rw [walk, ih, ih (x+e c-e a), walk, walk, walk]
    simp only [shift_edges]
    omega
  | nil =>
    let P := ∀ i, i ≠ v → -(b i : ℤ) ≤ x i ∧ x i ≤ b i
    have eq (m : ℕ) (t : ℤ) : box (update b v m) (shift x v t) =
        if P ∧ -(m:ℤ) ≤ x v + t ∧ x v + t ≤ m then 1 else 0 := by
      unfold box
      congr 1
      apply propext
      constructor
      · intro h
        exact ⟨fun i hi => by simpa [shift, hi] using h i, by simpa [shift] using h v⟩
      · intro h i
        by_cases hi : i = v
        · simpa [shift, hi] using h.2
        simpa [shift,hi] using h.1 i hi
    have eq0 := eq (b v) 0
    simp [shift] at eq0
    simp only [walk, eq0, eq]
    by_cases h : P
    · simp only [h, true_and]
      rcases hs with rfl|rfl <;> simp only [one_mul, neg_mul] <;> split_ifs <;> omega
    simp [h]

variable [Fintype V]

theorem width_lt (b : V → ℕ) (v : V) (m : ℕ) (hm : m < b v) :
    ∑ i, update b v m i < ∑ i, b i := by
  apply Finset.sum_lt_sum _ ⟨v, Finset.mem_univ _, by simpa using hm⟩
  intro i _
  by_cases hi : i = v <;> simp [hi, hm.le]

/-- Orientations in a translated integer box, compared with a less
one-sided translation in the same parity class. -/
theorem compare (G : List (V × V)) (b : V → ℕ) (x y : V → ℤ)
    (h : Closer x y) : T G b x ≤ T G b y := by
  induction G using (measure (fun L : List (V × V) => L.length)).wf.induction generalizing b x y with
  | h G ih =>
    induction b using (measure (fun b : V → ℕ => ∑ i, b i)).wf.induction generalizing x y with
    | h b jb =>
      by_cases he : x = y
      · rw [he]
      obtain ⟨v,hv⟩ := Function.ne_iff.mp he
      have hh := h v
      have hp : x v > 0 := by omega
      by_cases hb : b v = 0
      · exact saturated G b x y h v hp hb fun H hH => ih H hH b
      let s : ℤ := if y v < 0 then -1 else 1
      have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
      rw [split_T G b x v (by omega) 1 (.inl rfl), split_T G b y v (by omega) s hs]
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
      · apply jb _ (width_lt b v _ (by omega)) _ _
        intro i
        by_cases hi : i = v
        · simp only [hi, shift, update_self, s]
          split <;> omega
        simpa [shift, hi] using h i
      · apply jb _ (width_lt b v _ (by omega)) _ _
        intro i
        by_cases hi : i = v
        · simp only [hi, shift, update_self, s]
          split <;> simp only [neg_mul, one_mul] <;> omega
        simpa [shift, hi] using h i
      · apply jb _ (width_lt b v _ (by omega)) _ _
        intro i
        by_cases hi : i = v
        · simp only [hi, shift, update_self, s]
          split <;> simp only [neg_mul, one_mul] <;> omega
        simpa [shift, hi] using h i

end
end BalancedArrays.Orient
