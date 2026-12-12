import Conjectures.SolusStableHypersimplex.Chains

/-!
The cut of a labelled sequence. Pair token a with token a+t in the sorted
list of length 2t. Track the distance between the partners, minus r.
Traversing t pairs ends at the reflection of the initial state.
-/

noncomputable section
namespace SolusStableHypersimplex.Transfer

open PowerSeries Finset
open scoped Classical
variable {n r d k t u v : ℕ} {s : Bool} {i j : Site d} {y : Seq}

structure Sorted (n r t : ℕ) (s : Bool) (y : Seq) : Prop where
  bd : ∀ a < 2*t, y a < n
  pad : ∀ a, 2*t ≤ a → y a = 0
  rise : rising s (2*t-1) y
  sep : ∀ a < t, y a + r + δ s ≤ y (a+t) ∧ y (a+t) + r + δ s ≤ y a + n

theorem Sorted.le (h : Sorted n r t s y) {a b : ℕ} (ha : a ≤ b) (hb : b < 2*t) :
    y a ≤ y b := mono h.rise ha (by omega)

def tokens (n r t : ℕ) (s : Bool) : Finset Seq :=
  (box (2*t) n).filter (Sorted n r t s)

theorem mem_tokens : y ∈ tokens n r t s ↔ Sorted n r t s y := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_box (fun a ha => (h.bd _ ha).le) h.pad

private def group (n r d k : ℕ) (y : Seq) : Site d × (ℕ × ℕ) × Site d :=
  let u := y k - y 0 + (y (k+(k+1)) - y (k+1))
  (idx d (y (k+1) - (y 0 + r)), (u,n-u),idx d (y (k+(k+1)) - (y k + r)))

private def AtCut (r k u : ℕ) (i j : Site d) (y : Seq) :=
  y (k+1) = y 0 + r + i.val ∧ y (k+(k+1)) = y k + r + j.val ∧
  y k + y (k+(k+1)) = u + y 0 + y (k+1)

private theorem classify (hn : n=2*r+d) (h : Sorted n r (k+1) s y) (uv : u+v=n) :
    group n r d k y = (i,(u,v),j) ↔ AtCut r k u i j y := by
  have a := h.sep 0 (by omega)
  rw [zero_add] at a
  have b := h.sep k (by omega)
  have c := h.le (a:=0) (b:=k) (by omega) (by omega)
  have e := h.le (a:=k+1) (b:=k+(k+1)) (by omega) (by omega)
  simp only [group,Prod.mk.injEq,AtCut,idx,Fin.ext_iff]
  omega

private def splitPair (k : ℕ) (y : Seq) : Pair :=
  (fun a => if a ≤ k then y a - y 0 else 0,
   fun a => if a ≤ k then y (a+(k+1)) - y (k+1) else 0)

private def ends (v : ℕ) (j l : Site d) := (v+l.val-j.val)/2

private theorem pieces (hn : n=2*r+d) (h : Sorted n r (k+1) s y) (uv : u+v=n)
    (e : AtCut r k u i j y) :
    Gap s v j i.rev ∧ splitPair k y ∈ chains s k u i j ∧ y 0 < ends v j i.rev := by
  unfold AtCut at e
  have a := h.le (a:=0) (b:=k) (by omega) (by omega)
  have b := h.le (a:=k+1) (b:=k+(k+1)) (by omega) (by omega)
  have c := h.sep k (by omega)
  have g := h.rise k (by omega)
  have f := h.bd (k+(k+1)) (by omega)
  have R : i.rev.val = d-i.val := by rw [Fin.val_rev]; omega
  have ds : δ s ≤ 1 := by unfold δ; split <;> omega
  refine ⟨⟨by unfold inside; omega, y (k+1)-y k, y 0+n-y (k+(k+1)),by omega⟩,
    mem_chains.mpr ?_,by unfold ends; omega⟩
  constructor
  · simp [splitPair]
  · simp [splitPair]; omega
  · intro l hl; simp [splitPair,not_le.mpr hl]
  · intro l hl
    have x := h.rise l (by omega)
    have z := h.le (a:=0) (b:=l) (by omega) (by omega)
    simp only [splitPair, Nat.le_of_lt hl,show l+1≤k by omega,ite_true]; omega
  · intro l hl
    have x := h.rise (l+(k+1)) (by omega)
    have z := h.le (a:=k+1) (b:=l+(k+1)) (by omega) (by omega)
    simp only [splitPair, Nat.le_of_lt hl,show l+1≤k by omega,ite_true,
      show l+1+(k+1)=l+(k+1)+1 by omega]; omega
  · intro l hl
    have x := h.sep l (by omega)
    have z := h.le (a:=0) (b:=l) (by omega) (by omega)
    have w := h.le (a:=k+1) (b:=l+(k+1)) (by omega) (by omega)
    simp only [splitPair,Nat.le_of_lt hl,ite_true]; omega

private def joinPair (k r : ℕ) (i : Site d) (x : ℕ) (p : Pair) : Seq :=
  fun l => if l ≤ k then x + p.1 l else if l < 2*(k+1) then
    x+r+i.val+p.2 (l-(k+1)) else 0

private theorem joins (hn : n=2*r+d) (uv : u+v=n) (ok : Gap s v j i.rev)
    {p : Pair} (hp : p ∈ chains s k u i j) {x : ℕ} (hx : x < ends v j i.rev) :
    let y := joinPair k r i x p
    Sorted n r (k+1) s y ∧ AtCut r k u i j y ∧ splitPair k y = p ∧ y 0 = x := by
  intro y
  have h := mem_chains.mp hp
  have L (l : ℕ) (hl : l ≤ k) : y l = x + p.1 l := by simp [y,joinPair,hl]
  have R (l : ℕ) (hl : l ≤ k) : y (l+(k+1)) = x+r+i.val+p.2 l := by
    simp [y,joinPair,show ¬ l+(k+1)≤k by omega,show l+(k+1)<2*(k+1) by omega]
  have f := L 0 (by omega)
  have g := R 0 (by omega)
  rw [zero_add] at g
  have e := h.start
  have c := h.stop
  obtain ⟨A,a,b,H⟩ := ok
  unfold inside at A
  unfold ends at hx
  rw [Fin.val_rev] at H hx
  refine ⟨?_,?_,?_,by omega⟩
  · constructor
    · intro l hl
      by_cases bl : l≤k
      · have z := mono h.left bl le_rfl
        rw [L _ bl]; omega
      obtain ⟨m,hm,rfl⟩ : ∃ m, m ≤ k ∧ l=m+(k+1) := ⟨l-(k+1),by omega,by omega⟩
      have z := mono h.right hm le_rfl
      rw [R _ hm]; omega
    · intro l hl
      simp [y,joinPair,not_lt.mpr hl,show ¬l≤k by omega]
    · intro l hl
      rcases lt_trichotomy l k with bl|rfl|bl
      · rw [L _ (by omega),L _ (by omega)]
        have z := h.left l bl
        omega
      · rw [L _ le_rfl]; omega
      obtain ⟨m,hm,rfl⟩ : ∃ m, m < k ∧ l=m+(k+1) := ⟨l-(k+1),by omega,by omega⟩
      rw [R _ (by omega), show m+(k+1)+1=m+1+(k+1) by omega, R _ (by omega)]
      have z := h.right m hm
      omega
    · intro l hl
      rw [L _ (by omega),R _ (by omega)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with rfl|b'
      · omega
      have z := h.band l b'; omega
  · unfold AtCut
    rw [L k le_rfl,R k le_rfl]; omega
  · have H' (l : ℕ) : (splitPair k y).1 l = p.1 l ∧ (splitPair k y).2 l = p.2 l := by
      by_cases hl : l≤k
      · simp only [splitPair,hl,ite_true,L l hl,R l hl]; omega
      · have z := h.pad l (by omega)
        simp [splitPair,hl,z]
    exact Prod.ext (funext fun l => (H' l).1) (funext fun l => (H' l).2)


private theorem reconstruct (h : Sorted n r (k+1) s y) (e : AtCut r k u i j y) :
    joinPair k r i (y 0) (splitPair k y) = y := by
  funext l
  have H := e.1
  by_cases a : l ≤ k
  · have := h.le (a:=0) (b:=l) (by omega) (by omega)
    simp only [joinPair,splitPair,a,ite_true]; omega
  by_cases b : l < 2*(k+1)
  · have := h.le (a:=k+1) (b:=l) (by omega) b
    simp only [joinPair,splitPair,a,b,ite_false,ite_true,show l-(k+1)≤k by omega,
      show l-(k+1)+(k+1)=l by omega]; omega
  simp [joinPair,a,b,h.pad l (by omega)]

private theorem count_group (hn : n=2*r+d) (s : Bool) (k : ℕ) (uv : u+v=n) (i j : Site d) :
    (↑((tokens n r (k+1) s).filter
         (fun y => group n r d k y = (i,(u,v),j))).card : ℤ)
     = coeff u (T d s ^ k) i j * coeff v (T d s) j i.rev * ends v j i.rev := by
  rw [step]
  split
  next ok =>
    rw [mul_one,← powers,← Nat.cast_mul,← card_range (ends v j i.rev),← card_product]
    congr 1
    apply card_bij' (fun y _ => (splitPair k y,y 0))
      (fun p _ => joinPair k r i p.2 p.1)
    · intro y hy
      obtain ⟨h,e⟩ := mem_filter.mp hy
      rw [mem_tokens] at h
      obtain ⟨_,a,b⟩ := pieces hn h uv ((classify hn h uv).mp e)
      exact mem_product.mpr ⟨a,mem_range.mpr b⟩
    · intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      obtain ⟨h,e,_⟩ := joins hn uv ok a (mem_range.mp b)
      exact mem_filter.mpr ⟨mem_tokens.mpr h,(classify hn h uv).mpr e⟩
    · intro y hy
      obtain ⟨h,e⟩ := mem_filter.mp hy
      rw [mem_tokens] at h
      exact reconstruct h ((classify hn h uv).mp e)
    · intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      obtain ⟨_,_,h,g⟩ := joins hn uv ok a (mem_range.mp b)
      exact Prod.ext h g
  next bad =>
    have e : (tokens n r (k+1) s).filter
         (fun y => group n r d k y = (i,(u,v),j)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨h,e⟩ := mem_filter.mp hy
      rw [mem_tokens] at h
      exact bad (pieces hn h uv ((classify hn h uv).mp e)).1
    simp [e]

private theorem weight (s : Bool) (v : ℕ) (i j : Site d) :
    coeff v (T d s) j i.rev * (ends v j i.rev : ℤ) +
      coeff v (T d s) j.rev i * (ends v j.rev i : ℤ) =
    coeff v (D (T d s)) j i.rev := by
  rw [← Fin.rev_rev i,Fin.rev_rev (Fin.rev i),rev_T s v j,Fin.rev_rev,mark,
    Matrix.smul_apply, nsmul_eq_mul,← mul_add, mul_comm,step]
  split
  next ok =>
    obtain ⟨_,a,b,h⟩ := ok
    unfold ends
    rw [Fin.val_rev] at h
    rw [Fin.val_rev,Fin.val_rev]
    congr 1
    omega
  · simp

theorem marked (hn : n=2*r+d) (s : Bool) (k : ℕ) :
    2 * (↑(tokens n r (k+1) s).card : ℤ) =
    twist (coeff n (T d s ^ k * D (T d s))) := by
  let f (i j : Site d) (p : ℕ × ℕ) :=
    coeff p.1 (T d s ^ k) i j * coeff p.2 (T d s) j i.rev * (ends p.2 j i.rev : ℤ)
  have H (y) (hy : y ∈ tokens n r (k+1) s) :
      group n r d k y ∈ univ ×ˢ (antidiagonal n ×ˢ univ) := by
    have h := mem_tokens.mp hy
    have a := h.le (a:=k) (b:=k+1) (by omega) (by omega)
    have a' := h.bd k (by omega)
    have b := h.bd (k+(k+1)) (by omega)
    simp only [group,mem_product,mem_antidiagonal,mem_univ,true_and,and_true]; omega
  have C : (↑(tokens n r (k+1) s).card : ℤ) =
      ∑ i, ∑ p ∈ antidiagonal n, ∑ j, f i j p := by
    rw [count_fibers _ _ _ H,sum_product]
    apply sum_congr rfl
    intro i _
    rw [sum_product]
    apply sum_congr rfl
    rintro ⟨u,v⟩ hp
    apply sum_congr rfl
    intro j _
    exact count_group hn s k (mem_antidiagonal.mp hp) i j
  have C' : (↑(tokens n r (k+1) s).card : ℤ) =
      ∑ i : Site d, ∑ p ∈ antidiagonal n, ∑ j : Site d, f i.rev j.rev p := by
    rw [C,← Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro p _
    exact (Equiv.sum_comp Fin.revPerm _).symm
  rw [two_mul,congrArg₂ (· + ·) C' C] -- average the two orientations
  simp only [twist,coeff_mul,Matrix.sum_apply,Matrix.mul_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro j _
  simp only [f,Fin.rev_rev,rev_pow,mul_assoc]
  rw [← mul_add,← weight s p.2 i j,add_comm (_ * (_ : ℤ)) (_ * (_ : ℤ))]

end SolusStableHypersimplex.Transfer
