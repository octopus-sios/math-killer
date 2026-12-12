import Conjectures.YiboGaoWeylConvexBalance.Prices

namespace YiboGaoWeylConvexBalance.Diagram

/-! Centring a connected component at a vertex of greatest weight. -/

noncomputable section
open Classical
open Finset
variable {B : Type} {M : CoxeterMatrix B}

abbrev Linked (M : CoxeterMatrix B) := Relation.EqvGen (Adj M)

namespace Ray
variable {q : Budget M} {r : B} {a b d : Ray q r}

theorem packed [Fintype B] (maximum : ∀ s, Adj M r s → q.x s ≤ q.x r) :
    ∃ a b d : Ray q r, Pack a b d := by
  classical
  by_cases first : ∃ s, Adj M r s
  swap
  · exact ⟨empty q r,empty q r,empty q r,by
      constructor
      · simp [Apart,empty]
      · simp [Apart,empty]
      · simp [Apart,empty]
      · exact fun s e => False.elim (first ⟨s,e⟩)⟩
  obtain ⟨s,hs⟩ := first
  obtain ⟨a,p,f⟩ := exist_ray hs (maximum _ hs)
  by_cases sec : ∃ t, Adj M r t ∧ t ≠ s
  swap
  · refine ⟨a,empty q r,empty q r,by simp [Apart,empty],by simp [Apart,empty],
      by simp [Apart,empty],fun t e => .inl ⟨p,?_⟩⟩
    rw [f]; exact Eq.symm (Classical.byContradiction fun g => sec ⟨t,e,g⟩)
  obtain ⟨t,ht,ts⟩ := sec
  obtain ⟨b,w,g⟩ := exist_ray ht (maximum _ ht)
  have ab : Apart a b := by simp [Apart,f,g,Ne.symm ts]
  by_cases third : ∃ u, Adj M r u ∧ u ≠ s ∧ u ≠ t
  swap
  · refine ⟨a,b,empty q r,ab,by simp [Apart,empty],by simp [Apart,empty],fun u e => ?_⟩
    by_cases h : u = s
    · exact .inl ⟨p,f.trans h.symm⟩
    exact .inr (.inl ⟨w,g.trans (Eq.symm (Classical.byContradiction fun j => third ⟨u,e,h,j⟩))⟩)
  obtain ⟨u,hu,us,ut⟩ := third
  obtain ⟨d,y,k⟩ := exist_ray hu (maximum _ hu)
  refine ⟨a,b,d,ab,by simp [Apart,f,k,Ne.symm us],by simp [Apart,g,k,Ne.symm ut],
    fun v e => ?_⟩
  by_cases vs : v = s
  · exact .inl ⟨p,f.trans vs.symm⟩
  by_cases vt : v = t
  · exact .inr (.inl ⟨w,g.trans vt.symm⟩)
  by_cases vu : v = u
  · exact .inr (.inr ⟨y,k.trans vu.symm⟩)
  have lt : q.fee r v + (q.fee r u + (q.fee r t + q.fee r s)) < 2 * q.x r := by
    simpa [Budget.fee,vs,vt,vu,us,ut,ts] using q.bound r {v,u,t,s}
  linarith [q.half hs,q.half ht,q.half hu,q.half e]

lemma depth {i j : ℕ} (hi : i ≤ a.n) (hj : j ≤ b.n) (eq : a.f i = b.f j) :
    i = j ∧ (i = 0 ∨ a.f 1 = b.f 1) := by
  induction i generalizing j with
  | zero =>
    rw [a.zero] at eq
    cases j with
    | zero => simp
    | succ j => exact False.elim ((b.below (by omega : j < b.n)).1 eq.symm)
  | succ i ih =>
    cases j with
    | zero =>
      rw [b.zero] at eq
      exact False.elim ((a.below (by omega : i < a.n)).1 eq)
    | succ j =>
      have u := a.up (by omega : i < a.n)
      rw [eq] at u
      obtain ⟨e,g⟩ := ih (by omega) (by omega : j ≤ b.n)
        (q.parent u (b.up (by omega : j < b.n)))
      subst j
      refine ⟨rfl,.inr ?_⟩
      rcases g with rfl|g
      · exact eq
      exact g

lemma linked {i : ℕ} (h : i ≤ a.n) : Linked M r (a.f i) := by
  induction i with
  | zero => rw [a.zero]; exact .refl _
  | succ i ih =>
    exact .trans _ _ _ (ih (by omega)) (.rel _ _ (a.step _ h).1)

end Ray

abbrev Slots := Fin 3 × ℕ
abbrev Spec := Fin 3 → Profile

def table (t : Spec) (x y : Slots) : ℕ :=
  if x.2 = y.2 ∧ (x.2 = 0 ∨ x.1 = y.1) then 1
  else if x.2 + 1 = y.2 ∧ (x.2 = 0 ∨ x.1 = y.1) then
    if x.2 = 0 then (t y.1).2 else 3
  else if y.2 + 1 = x.2 ∧ (y.2 = 0 ∨ x.1 = y.1) then
    if y.2 = 0 then (t x.1).2 else 3
  else 2

def Fits {n : ℕ} (t : Spec) (N : CoxeterMatrix (Fin n)) (p : Fin n → Slots) : Prop :=
  (∀ i, (p i).2 ≤ (t (p i).1).1) ∧
  (∀ j, ∀ k : Fin ((t j).1 + 1), ∃ i, (p i).2 = k.val ∧ (k.val = 0 ∨ (p i).1 = j)) ∧
  (∀ i j, N i j = table t (p i) (p j))

def Placement (M : CoxeterMatrix B) (r : B) {n : ℕ} (N : CoxeterMatrix (Fin n)) :=
  ∃ e : Fin n → B, (∀ i j, M (e i) (e j) = N i j) ∧
    ∀ x, (∃ i, e i = x) ↔ Linked M r x

variable {q : Budget M} {r : B}

structure Star (q : Budget M) (r : B) where
  arm : Fin 3 → Ray q r
  disj : ∀ i j, i ≠ j → Ray.Apart (arm i) (arm j)
  support : ∀ s, Adj M r s → ∃ j, 0 < (arm j).n ∧ (arm j).f 1 = s

namespace Star

variable (S : Star q r)

def spec (j : Fin 3) := (S.arm j).shape
def node (x : Slots) := (S.arm x.1).f x.2

lemma same {u v : Fin 3} {i j : ℕ} (hi : i ≤ (S.arm u).n) (hj : j ≤ (S.arm v).n) :
    (S.arm u).f i = (S.arm v).f j ↔ i = j ∧ (i = 0 ∨ u = v) := by
  constructor
  · intro e
    obtain ⟨l,g⟩ := Ray.depth hi hj e
    refine ⟨l,?_⟩
    by_cases z : i = 0
    · exact .inl z
    exact .inr (Classical.byContradiction fun ne =>
      S.disj u v ne (by omega) (by omega) (g.resolve_left z))
  · rintro ⟨rfl,rfl|rfl⟩
    · rw [Ray.zero,Ray.zero]
    · rfl

lemma entry_aux {u v : Fin 3} {i j : ℕ} (hi : i ≤ (S.arm u).n) (hj : j ≤ (S.arm v).n)
    (le : i ≤ j) :
    M ((S.arm u).f i) ((S.arm v).f j) = table S.spec (u,i) (v,j) := by
  unfold table
  dsimp only
  split
  next e => rw [(S.same hi hj).mpr e,M.diagonal]
  next ne =>
    have diff := mt (S.same hi hj).mp ne
    split
    next e =>
      obtain ⟨rfl',g⟩ := e
      subst j
      rw [(S.same hi (show i ≤ (S.arm v).n by omega)).mpr ⟨rfl,g⟩]
      cases i with
      | zero =>
        rw [Ray.zero]
        simp [spec,Ray.shape,Ray.label,show (S.arm v).n ≠ 0 by omega]
      | succ i =>
        rw [(S.arm v).simple i (by omega)]
        simp
    next no =>
      rw [if_neg (by omega : ¬(j+1 = i ∧ (j = 0 ∨ u = v)))]
      by_contra e
      have g : Adj M ((S.arm v).f j) ((S.arm u).f i) := Adj.symm ⟨diff,e⟩
      cases j with
      | zero => exact ne ⟨by omega,.inl (by omega)⟩
      | succ j =>
        rcases (S.arm v).full j hj _ g with h|⟨l,h⟩
        · obtain ⟨k,d⟩ := (S.same hi (show j ≤ (S.arm v).n by omega)).mp h
          exact no ⟨by omega,d⟩
        · have := (Ray.depth hi (show j+2 ≤ (S.arm v).n by omega) h).1
          omega

set_option maxHeartbeats 600000 in
lemma entry (x y : Slots) (hi : x.2 ≤ (S.spec x.1).1) (hj : y.2 ≤ (S.spec y.1).1) :
    M (S.node x) (S.node y) = table S.spec x y := by
  rcases le_total x.2 y.2 with l|l
  · exact S.entry_aux hi hj l
  rw [M.symmetric,show M (S.node y) (S.node x) = table S.spec y x from S.entry_aux hj hi l]
  unfold table
  split_ifs <;> first | rfl | omega

def covered (z : B) := ∃ j k, k ≤ (S.arm j).n ∧ (S.arm j).f k = z

lemma covers {x y : B} (h : Adj M x y) (g : S.covered x) : S.covered y := by
  obtain ⟨j,k,l,rfl⟩ := g
  cases k with
  | zero =>
    rw [Ray.zero] at h
    obtain ⟨i,p,e⟩ := S.support y h
    exact ⟨i,1,p,e⟩
  | succ k =>
    rcases (S.arm j).full k l y h with e|⟨p,e⟩
    · exact ⟨j,k,by omega,e.symm⟩
    · exact ⟨j,k+2,p,e.symm⟩

lemma all {x y : B} (h : Linked M x y) : S.covered x ↔ S.covered y := by
  induction h with
  | rel x y e => exact ⟨S.covers e,S.covers e.symm⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h g => exact h.trans g

lemma place {n : ℕ} {N : CoxeterMatrix (Fin n)} (p : Fin n → Slots)
    (fits : Fits S.spec N p) : Placement M r N := by
  refine ⟨fun i => S.node (p i),fun i j => (S.entry _ _ (fits.1 i)
    (fits.1 j)).trans (fits.2.2 i j).symm,fun x => ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact Ray.linked (a := S.arm (p i).1) (i := (p i).2) (fits.1 i)
  · intro h
    obtain ⟨j,k,l,e⟩ := (S.all h).mp ⟨0,0,Nat.zero_le _,(S.arm 0).zero⟩
    obtain ⟨i,g⟩ := fits.2.1 j ⟨k,Nat.lt_succ_of_le l⟩
    exact ⟨i,((S.same (u := (p i).1) (i := (p i).2) (fits.1 i) l).mpr ⟨g.1,by rw [g.1]; exact g.2⟩).trans e⟩

end Star
end

end YiboGaoWeylConvexBalance.Diagram
