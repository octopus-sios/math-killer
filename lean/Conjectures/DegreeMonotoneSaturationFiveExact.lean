import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Conjectures.DegreeMonotoneSaturationFive

/-!
Sharp defect gap and all orders for degree-monotone saturation at five.
This continues the proof using the notation and insertion obstructions
of DegreeMonotoneSaturationFive. The seven-vertex block there is also
Caro–Lauri–Zarb's G₃ after Lemma 2.2 (the construction, not the path
order claim). See PROOF.md for the credit to He for the obstructions.
-/
namespace DegreeMonotoneSaturationFive.Graph
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V}
  {a b c d e i j k p q r s t u v w x y z : V}

/-- A potential counterexample to the gap. -/
structure Near (G : Graph V) (z : V) : Prop where
  sat : G.Saturated
  n : 5 ≤ Fintype.card V
  max : G.Maximal z
  top : 3 ≤ G.deg z
  cap : 6 * G.edges ≤ 7 * Fintype.card V + 4

def nbr (G : Graph V) (x : V) := univ.filter fun y => G.adj x y
def ups (G : Graph V) (x : V) := univ.filter fun y => 3 ≤ G.deg y ∧ G.adj x y
def singles (G : Graph V) := univ.filter fun x => G.deg x ≤ 2 ∧ #(G.ups x) = 2

omit [DecidableEq V] in
@[simp] lemma memN : y ∈ G.nbr x ↔ G.adj x y := by simp [nbr]
omit [DecidableEq V] in
@[simp] lemma memU : y ∈ G.ups x ↔ 3 ≤ G.deg y ∧ G.adj x y := by simp [ups]
omit [DecidableEq V] in
@[simp] lemma memH : x ∈ G.high ↔ 3 ≤ G.deg x := by simp [high]
omit [DecidableEq V] in
@[simp] lemma memS : x ∈ G.singles ↔ G.deg x ≤ 2 ∧ #(G.ups x) = 2 := by simp [singles]
omit [DecidableEq V] in
lemma cardN (G : Graph V) (x : V) : #(G.nbr x) = G.deg x := by simp [deg,nbr]
omit [DecidableEq V] in
lemma subU (G : Graph V) (x : V) : G.ups x ⊆ G.nbr x := by
  intro y h
  exact memN.mpr (memU.mp h).2
omit [DecidableEq V] in
lemma ubU (G : Graph V) (x : V) : #(G.ups x) ≤ G.deg x :=
  (card_le_card (G.subU x)).trans_eq (G.cardN x)

omit [DecidableEq V] in
lemma singleHigh (h : x ∈ G.singles) (e : G.adj x y) : 3 ≤ G.deg y := by
  obtain ⟨l,c⟩ := memS.mp h
  have eq := eq_of_subset_of_card_le (G.subU x) (by rw [c,cardN]; exact l)
  have f := memN.mpr e
  rw [← eq] at f
  exact (memU.mp f).1

omit [DecidableEq V] in
lemma isSingle (lo : G.deg x ≤ 2) (a : 3 ≤ G.deg p) (b : 3 ≤ G.deg q)
    (ne : p ≠ q) (e : G.adj x p) (f : G.adj x q) : x ∈ G.singles := by
  have : 1 < #(G.ups x) := one_lt_card.mpr ⟨p,memU.mpr ⟨a,e⟩,q,memU.mpr ⟨b,f⟩,ne⟩
  exact memS.mpr ⟨lo, by have := G.ubU x; omega⟩

omit [DecidableEq V] in
lemma zeroU : #(G.ups x) = 0 ↔ G.Bare x := by
  rw [card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  simp [Bare]
  grind

lemma Near.seen (h : G.Near z) (lo : G.deg x ≤ 2) : 1 ≤ #(G.ups x) := by
  have h0 := mt zeroU.mp (lowSees h.sat h.max h.top lo)
  omega

lemma Near.pos (h : G.Near z) (x : V) : 1 ≤ G.deg x := by
  by_contra l
  exact l ((h.seen (by omega : G.deg x ≤ 2)).trans (G.ubU x))

/-- Weight at a high vertex in excess of three. -/
def excess (G : Graph V) := G.mass - 3 * #G.high

omit [DecidableEq V] in
lemma mass_split (G : Graph V) : G.mass = 3 * #G.high + G.excess :=
  (Nat.add_sub_of_le G.highMass).symm

omit [DecidableEq V] in
lemma coreSum (G : Graph V) : (∑ x ∈ G.high, #(G.ups x)) = 2 * G.core.edges := by
  rw [← hand,high,sum_filter]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [deg]
  by_cases hx : 3 ≤ G.deg x <;> simp [core,hx,ups]

lemma Near.count (h : G.Near z) :
    G.mass + #G.high = 2 * G.core.edges + Fintype.card V + #G.singles := by
  have eq : G.mass = ∑ x, #(G.ups x) := by rw [mass_eq]; simp [ups]
  rw [eq,← coreSum,high,singles,card_eq_sum_ones (s := univ.filter _),
    card_eq_sum_ones (s := univ.filter _),sum_filter,sum_filter,sum_filter,← card_univ,
    card_eq_sum_ones (s := univ),← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : 3 ≤ G.deg x
  · have l : ¬G.deg x ≤ 2 := by omega
    simp [hx,l]
  have u := h.seen (by omega : G.deg x ≤ 2)
  have m := G.ubU x
  split_ifs <;> omega

lemma Near.balance (h : G.Near z) :
    2 * G.edges + #G.leaf = 2 * Fintype.card V + #G.high + G.excess := by
  have := G.total h.pos
  have := G.mass_split
  omega

lemma Near.smallCost (h : G.Near z) (l : #G.leaf = 0) :
    2 * G.excess + 2 * G.core.edges + #G.singles ≤ #G.high + 4 := by
  have := h.cap
  have := h.count
  have := h.balance
  have := G.mass_split
  omega

omit [DecidableEq V] in
lemma excessSum (G : Graph V) : (∑ x ∈ G.high, (G.deg x - 3)) = G.excess := by
  have eq : (∑ x ∈ G.high, (G.deg x - 3)) + 3 * #G.high = G.mass := by
    rw [show 3 * #G.high = ∑ _x ∈ G.high, 3 by simp [mul_comm], ← sum_add_distrib]
    apply sum_congr rfl
    intro x h
    exact Nat.sub_add_cancel (memH.mp h)
  unfold excess
  omega

omit [DecidableEq V] in
lemma deg_cap (G : Graph V) (x : V) : G.deg x ≤ 3 + G.excess := by
  by_cases hx : 3 ≤ G.deg x
  · have l := sum_le_sum_of_subset (f := fun y => G.deg y - 3)
      (singleton_subset_iff.mpr (memH.mpr hx))
    rw [sum_singleton,excessSum] at l
    omega
  omega

lemma deg_pair (G : Graph V) (ne : x ≠ y) : G.deg x + G.deg y ≤ 6 + G.excess := by
  by_cases hx : 3 ≤ G.deg x
  · by_cases hy : 3 ≤ G.deg y
    · have l := sum_le_sum_of_subset (f := fun v => G.deg v - 3)
        (show ({x,y} : Finset V) ⊆ G.high by simp [insert_subset_iff,hx,hy])
      rw [sum_insert (by simpa using ne),sum_singleton,excessSum] at l
      omega
    have := G.deg_cap x
    omega
  have := G.deg_cap y
  omega

lemma coreBudget {A : Finset V} (ha : A ⊆ G.high) (k : ℕ)
    (bare : #(G.high.filter (fun v => #(G.ups v) = 0)) ≤ k) :
    (∑ v ∈ A, #(G.ups v)) + #G.high ≤ 2 * G.core.edges + #A + k := by
  let B := G.high \ A
  have cost : #B ≤ (∑ v ∈ B, #(G.ups v)) + k := by
    have sub : B.filter (fun v => #(G.ups v) = 0) ⊆
        G.high.filter (fun v => #(G.ups v) = 0) :=
      filter_subset_filter _ sdiff_subset
    apply le_trans _ (Nat.add_le_add_left ((card_le_card sub).trans bare) _)
    rw [card_eq_sum_ones (s := B.filter _), sum_filter,← sum_add_distrib,card_eq_sum_ones]
    exact sum_le_sum fun _ _ => by split <;> omega
  have base : (∑ v ∈ B, #(G.ups v)) + (∑ v ∈ A, #(G.ups v)) = 2 * G.core.edges := by
    rw [← coreSum,← sum_sdiff ha]
  have eq : #B = #G.high - #A := card_sdiff_of_subset ha
  omega

lemma Near.budget (h : G.Near z) {A : Finset V} (ha : A ⊆ G.high) :
    (∑ v ∈ A, #(G.ups v)) + #G.high ≤ 2 * G.core.edges + #A + 1 := by
  apply coreBudget ha
  exact card_le_one.mpr fun _ hp _ hq => bareUnique h.sat h.max h.top
    (zeroU.mp (mem_filter.mp hp).2) (zeroU.mp (mem_filter.mp hq).2)

lemma Near.notBare (h : G.Near z) (hi : 3 ≤ G.deg x) (lt : G.deg x < G.deg z) :
    1 ≤ #(G.ups x) := by
  by_contra l
  have b : G.Bare x := zeroU.mp (by omega)
  have miss : ¬G.adj x z := by intro f; have := b z f; have := h.top; omega
  rcases sinks h.sat (by rintro rfl; omega) miss
      (fun y f => (b y f).trans (by omega)) h.max.sink with p | ⟨_,_,_,_,_,_,_,le⟩
  · exact noBareTail h.sat h.max h.top b p
  omega

lemma Near.topBudget (h : G.Near z) (unique : ∀ x, x ≠ z → G.deg x < G.deg z) :
    #(G.ups z) + #G.high ≤ 2 * G.core.edges + 1 := by
  have ha := memH.mpr h.top
  have i : ∑ v ∈ G.high, (if v = z then #(G.ups z) else 1) ≤ 2 * G.core.edges := by
    rw [← coreSum]
    apply sum_le_sum
    intro v hv
    split
    · subst v; exact le_rfl
    · exact h.notBare (memH.mp hv) (unique _ ‹_›)
  rw [← add_sum_erase _ _ ha] at i
  have e : (∑ v ∈ G.high.erase z, if v = z then #(G.ups z) else 1) = #(G.high.erase z) := by
    rw [card_eq_sum_ones (s := G.high.erase z)]
    apply sum_congr rfl
    intro v hv
    simp [(mem_erase.mp hv).1]
  rw [e,card_erase_of_mem ha,ite_eq_left rfl] at i
  omega

lemma Near.noLow (h : G.Near z) (ab : G.adj a b) (bc : G.adj b c) (ac : a ≠ c)
    (la : G.deg a ≤ 2) (lb : G.deg b ≤ 2) (lc : G.deg c ≤ 2) : False := by
  apply lowSees h.sat h.max h.top lb
  intro u e
  rcases either (G.sym ab) bc ac lb e with rfl | rfl <;> assumption

omit [DecidableEq V] in
lemma mate (l : #G.leaf = 0)
    (lx : G.deg x ≤ 2) (ns : x ∉ G.singles) : ∃ w, G.adj x w ∧ G.deg w ≤ 2 := by
  have dx : G.deg x = 2 := by
    by_contra ht
    have := card_pos.mpr (show G.leaf.Nonempty from ⟨x,by simp [leaf]; omega⟩)
    omega
  by_contra! no
  have eq : G.ups x = G.nbr x := by
    apply Subset.antisymm (G.subU x)
    intro w e
    exact memU.mpr ⟨no w (memN.mp e),memN.mp e⟩
  exact ns (memS.mpr ⟨lx, by rw [eq,cardN,dx]⟩)

lemma raised (G : Graph V) (x q : V) :
    G.up x q x = G.deg x + 1 ∧ G.up x q q = G.deg q + 1 := by simp [up]

lemma sameDeg (G : Graph V) (i : a ≠ x) (j : a ≠ q) :
    G.up x q a = G.deg a := by simp [up,i,j]

lemma terminal (qs : G.Sink q) (gt : G.deg x < G.deg q) (f : G.after x q a b)
    (ne : a ≠ b) : a ≠ q := by
  rintro rfl
  have m := (stop f (.inr rfl) qs).resolve_right ne.symm
  have k := f.2
  rw [m,(G.raised _ _).1,(G.raised _ _).2] at k
  omega

lemma toOld (f : G.after x q a b) (i : a ≠ q) (j : b ≠ q) : G.adj a b := by
  rcases f.1 with h | ⟨_,h⟩ | ⟨h,_⟩ <;> first | assumption | contradiction

lemma touch (sat : G.Saturated) (qs : G.Sink q)
    (ne : x ≠ q) (miss : ¬ G.adj x q) (lt : G.deg x < G.deg q) :
    ∃ a b c d e, G.after x q a b ∧ G.after x q b c ∧ G.after x q c d ∧ G.after x q d e ∧
      Distinct a b c d e ∧ (a = x ∨ b = x ∨ c = x ∨ d = x ∨ e = x) := by
  obtain ⟨a,b,c,d,e,f,g,r,s,t⟩ := sat.2 x q ne miss
  refine ⟨_,_,_,_,_,f,g,r,s,t,?_⟩
  by_contra! m
  have b0 : ¬Endpt x q b := not_or.mpr ⟨m.2.1,terminal qs lt g t.bc⟩
  have c0 : ¬Endpt x q c := not_or.mpr ⟨m.2.2.1,terminal qs lt r t.cd⟩
  have d0 : ¬Endpt x q d := not_or.mpr ⟨m.2.2.2.1,terminal qs lt s t.de⟩
  exact sat.1 ⟨_,_,_,_,_,down f b0,down g c0,down r d0,
    restore s d0 (fun he => (he.resolve_left m.2.2.2.2).symm ▸ qs),t⟩

/-- Insert from the end of a pair into a high sink q. Its attachment p
has no possible continuation of equal or higher degree except q. If p
is cubic, we require its other neighbours apart from q and x to be
singles, blocking a two-vertex prefix there. -/
lemma Near.pairTest (h : G.Near z) (lx : G.deg x ≤ 2) (lw : G.deg w ≤ 2)
    (xw : G.adj x w) (xp : G.adj x p) (hp : 3 ≤ G.deg p)
    (hq : 3 ≤ G.deg q) (qs : G.Sink q) (pq : p ≠ q)
    (last : ∀ v, G.adj p v → v ≠ q → G.deg v < G.deg p)
    (short : G.deg p = 3 → ∀ v, G.adj p v → v ≠ q → v ≠ x → v ∈ G.singles) :
    False := by
  have pw : p ≠ w := by rintro rfl; omega
  have uq {a} (e : G.adj x a) := either xp xw pw lx e
  have miss : ¬ G.adj x q := by
    intro f
    rcases uq f with e | e
    · exact pq e.symm
    rw [e] at hq; omega
  have lt : G.deg x < G.deg q := by omega
  have dx : G.up x q x = 3 := by
    have := two xp xw pw
    rw [(G.raised _ _).1]; omega
  have prev {a b} (f : G.after x q a b) (g : G.after x q b x)
      (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) : b = p := by
    have fi := terminal qs lt f ab
    have gi := terminal qs lt g bx
    have bx' := toOld g gi (by rintro rfl; omega)
    by_contra no
    have bw := (uq (G.sym bx')).resolve_left no
    have l : G.deg b ≤ 2 := bw.symm ▸ lw
    have s := down f (not_or.mpr ⟨bx,gi⟩)
    exact h.noLow s.1 bx' ax (s.2.trans l) l lx
  have succP {a b} (f : G.after x q x a) (g : G.after x q a b) (xa : x ≠ a)
      (ab : a ≠ b) : a = p := by
    have aq := terminal qs lt g ab
    have ea := toOld f (by rintro rfl; omega) aq
    have ge := f.2
    rw [dx,sameDeg G xa.symm aq] at ge
    exact (uq ea).resolve_right (by rintro rfl; omega)
  have suff {a b c} (f : G.after x q x a) (g : G.after x q a b) (k : G.after x q b c)
      (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b) (bc : b ≠ c) : False := by
    have ap := succP f g xa ab
    have s := down g (not_or.mpr ⟨xb.symm,terminal qs lt k bc⟩)
    subst a
    exact (last b s.1 (terminal qs lt k bc)).not_ge s.2
  have pref {a b c} (f : G.after x q a b) (g : G.after x q b c) (k : G.after x q c x)
      (bc : b ≠ c) (bx : b ≠ x) (cx : c ≠ x) : False := by
    have cp := prev g k bc bx cx
    have cq := terminal qs lt k cx
    have bq := terminal qs lt g bc
    have m := k.2
    rw [dx,sameDeg G cx cq] at m
    have F := down f (not_or.mpr ⟨bx,bq⟩)
    have R := down g (not_or.mpr ⟨cx,cq⟩)
    subst c
    have sb := short (by omega) _ (G.sym R.1) bq bx
    exact (show ¬ G.deg a ≤ 2 by have := singleHigh sb (G.sym F.1); omega)
      (F.2.trans (memS.mp sb).1)
  obtain ⟨a,b,c,d,e,f,g,r,s,t,m⟩ := touch h.sat qs (by rintro rfl; omega) miss lt
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact suff f g r t.ab t.ac t.bc t.cd
  · exact suff g r s t.bc t.bd t.cd t.de
  · exact t.bd ((prev f g t.ab t.ac t.bc).trans (succP r s t.cd t.de).symm)
  · exact pref f g r t.bc t.bd t.cd
  · exact pref g r s t.cd t.ce t.de

lemma threeN (hp : G.deg p = 3) (pq : G.adj p q) (pu : G.adj p u) (pv : G.adj p v)
    (qu : q ≠ u) (qv : q ≠ v) (uv : u ≠ v) : G.nbr p = {q,u,v} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,pq,pu,pv]
  · simp [cardN,hp,qu,qv,uv]

lemma threeHits (hp : G.deg p = 3) (pq : G.adj p q) (pu : G.adj p u)
    (qu : q ≠ u) : ∃ v, G.adj p v ∧ v ≠ q ∧ v ≠ u ∧ G.nbr p = {q,u,v} := by
  have sub : ({q,u} : Finset V) ⊆ G.nbr p := by simp [insert_subset_iff,pq,pu]
  have c : #(G.nbr p \ {q,u}) = 1 := by rw [card_sdiff_of_subset sub]; simp [cardN,hp,qu]
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < #(G.nbr p \ {q,u}))
  simp at hv
  exact ⟨v,hv.1,hv.2.1,hv.2.2,threeN hp pq pu hv.1 qu (Ne.symm hv.2.1) (Ne.symm hv.2.2)⟩

lemma Near.noMix (h : G.Near z) (l : #G.leaf = 0)
    (hp : G.deg p = 3) (mq : G.Maximal q) (pq : G.adj p q)
    (pu : G.adj p u) (su : u ∈ G.singles) (pv : G.adj p v) (lv : G.deg v ≤ 2) :
    v ∈ G.singles := by
  by_contra ns
  have hq := maxHigh h.sat h.n mq
  have lu := (memS.mp su).1
  have uv : u ≠ v := by rintro rfl; contradiction
  obtain ⟨w,vw,lw⟩ := mate l lv ns
  have N := threeN hp pq pu pv (by rintro rfl;omega) (by rintro rfl;omega) uv
  have sub (a) (f : G.adj p a) (nq : a ≠ q) : a = u ∨ a = v := by
    have := memN.mpr f
    simpa [N,nq] using this
  apply h.pairTest lv lw vw (G.sym pv) hp.ge hq mq.sink (ne_of pq)
  · intro a f nq
    rcases sub a f nq with rfl | rfl <;> omega
  · intro _ a f nq nv
    rwa [(sub a f nq).resolve_right nv]

def Dead (G : Graph V) (x : V) := ∀ y, ¬G.Tail x y

lemma dead_clique (sat : G.Saturated) (a : G.Maximal x) (b : G.Maximal y)
    (dx : G.Dead x) (dy : G.Dead y) (ne : x ≠ y) : G.adj x y := by
  by_contra miss
  exact (sinks sat ne miss a.sink b.sink).elim (dx _) (dy _)

lemma Near.dead (h : G.Near z)
    (ob : ∀ p, 3 ≤ G.deg p → G.adj x p → ∀ u, G.adj p u → u ≠ x → u ∈ G.singles) :
    G.Dead x := by
  rintro y ⟨a,b,c,f,g,k,t,_⟩
  by_cases lo : G.deg c ≤ 2
  · have l := g.2.trans lo
    exact h.noLow f.1 g.1 t.ac (f.2.trans l) l lo
  have s := ob c (by omega) (G.sym k.1) b (G.sym g.1) t.bd
  have ha := singleHigh s (G.sym f.1)
  have := f.2.trans (memS.mp s).1
  omega

omit [DecidableEq V] in
lemma sole (ct : #(G.ups p) = 1) (hq : 3 ≤ G.deg q) (pq : G.adj p q) :
    ∀ x, G.adj p x → x ≠ q → G.deg x ≤ 2 := by
  intro x px ne
  by_contra l
  exact ne (card_le_one.mp ct.le _ (memU.mpr ⟨by omega,px⟩) _ (memU.mpr ⟨hq,pq⟩))

omit [DecidableEq V] in
lemma twoHigh (hp : 3 ≤ G.deg p) (hq : 3 ≤ G.deg q) (ne : p ≠ q)
    (xp : G.adj x p) (xq : G.adj x q) : 2 ≤ #(G.ups x) :=
  one_lt_card.mpr ⟨_,memU.mpr ⟨hp,xp⟩,_,memU.mpr ⟨hq,xq⟩,ne⟩

lemma Near.star (h : G.Near z) (all : ∀ x, 3 ≤ G.deg x → x ≠ z → G.adj x z)
    (n : 2 ≤ #G.high) (k : 2 * G.core.edges ≤ 2 * (#G.high - 1)) :
    ∀ x, 3 ≤ G.deg x → x ≠ z → #(G.ups x) = 1 := by
  intro x hx ne
  have xz := all _ hx ne
  have ub : G.high.erase z ⊆ G.ups z := by
    intro w hw
    obtain ⟨i,j⟩ := mem_erase.mp hw
    exact memU.mpr ⟨memH.mp j,G.sym (all _ (memH.mp j) i)⟩
  have L := card_le_card ub
  rw [card_erase_of_mem (memH.mpr h.top)] at L
  have pos (v : V) (hv : v ∈ G.high) : 1 ≤ #(G.ups v) := by
    by_cases e : v = z
    · rw [e]; omega
    exact card_pos.mpr ⟨z,memU.mpr ⟨h.top,all _ (memH.mp hv) e⟩⟩
  have no : #(G.high.filter (fun v => #(G.ups v) = 0)) ≤ 0 := by
    rw [Nat.le_zero, card_eq_zero,eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨i,j⟩ := mem_filter.mp hv
    have := pos v i; omega
  have b := coreBudget (G := G) (A := {x,z}) (by simp [insert_subset_iff,hx,h.top]) 0 no
  simp [ne] at b
  have := pos x (memH.mpr hx)
  omega

lemma Near.leafless (h : G.Near z) : #G.leaf = 0 := by
  by_contra l
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero l)
  have lu : G.deg u ≤ 1 := (mem_filter.mp hu).2
  have L : #G.leaf ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    leaves h.sat h.max h.top (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have w := G.with_leaf h.sat h.max h.top lu
  have j := G.independent_low (noPair h.sat h.max h.top lu)
  have n := h.n
  have cap := h.cap
  have bal := h.balance
  have M := G.mass_split
  have b : G.edges = Fintype.card V + 1 ∨ G.edges = Fintype.card V + 2 := by omega
  have ex : G.excess = 1 := by omega
  have H : 2 ≤ #G.high := by omega
  have I : 2 * G.core.edges ≤ 2 * (#G.high - 1) := by omega
  have higher (v) (hv : 3 ≤ G.deg v) (ne : v ≠ z) : ∃ t, G.adj v t ∧ G.deg v < G.deg t := by
    by_contra! no
    exact ne (only (leafSink h.sat lu (by omega) no)
      (leafSink h.sat lu (by have := h.top;omega) h.max.sink) lu)
  obtain ⟨p,hp,pz⟩ := exists_mem_ne H z
  have cp := memH.mp hp
  obtain ⟨t,_,ht⟩ := higher _ cp pz
  have dz : G.deg z = 4 := by have := h.max t; have := G.deg_cap z; omega
  have below (v) (ne : v ≠ z) : G.deg v ≤ 3 := by have := G.deg_pair ne; omega
  have all (v) (hv : 3 ≤ G.deg v) (ne : v ≠ z) : G.adj v z := by
    obtain ⟨r,f,k⟩ := higher v hv ne
    by_cases eq : r = z
    · rwa [← eq]
    have := below r eq; omega
  have one := h.star all H I
  have dp := below p pz
  have uz := leafSink h.sat lu (by omega) h.max.sink
  obtain ⟨a,b,c,d,e,f,g,r,s,T⟩ := h.sat.2 u p (by rintro rfl;omega)
    (fun l => pz (only l uz lu))
  have up := G.raised u p
  have upz := sameDeg G (show z ≠ u by rintro rfl;omega) pz.symm
  have low {x y} (f : G.after u p x y) : 3 ≤ G.up u p y := by
    by_contra bad
    have X := (G.up_ge _ _ _).trans f.2
    have Y := G.up_ge u p y
    rcases f.1 with f | ⟨_,i⟩ | ⟨i,_⟩
    · exact noPair h.sat h.max h.top lu (by omega) (by omega) f
    · rw [i] at bad; omega
    · have a := f.2; rw [i] at a; omega
  have big {x} (hx : 4 ≤ G.up u p x) : Endpt z p x := by
    by_contra e
    obtain ⟨i,k⟩ := not_or.mp e
    have xo := below x i
    by_cases xu : x = u
    · rw [xu] at hx; omega
    rw [sameDeg G xu k] at hx
    omega
  have B := low f
  have C : 4 ≤ G.up u p c := by
    by_contra bad
    have le := g.2
    have bu : b ≠ u := by rintro rfl; omega
    have bp : b ≠ p := by rintro rfl; omega
    have bz : b ≠ z := by rintro rfl; omega
    have cu : c ≠ u := by rintro rfl; omega
    have cq : c ≠ p := by rintro rfl; omega
    have cz : c ≠ z := by rintro rfl; omega
    rw [sameDeg G bu bp] at B le
    rw [sameDeg G cu cq] at le
    exact (show ¬ G.deg c ≤ 2 by omega) (sole (one b B bz) h.top (all b B bz) c
      (toOld g bp cq) cz)
  exact noThree (big C) (big (C.trans r.2)) (big (C.trans (r.2.trans s.2))) T.cd T.ce T.de

/-- With two high vertices, of degrees five and three, promoting
the cubic along an edge from a pair at the maximum cannot work. -/
lemma Near.twoPeaks (h : G.Near z) (dz : G.deg z = 5) (H : #G.high = 2)
    (xz : G.adj x z) (lx : G.deg x ≤ 2) (xw : G.adj x w) (lw : G.deg w ≤ 2) :
    False := by
  obtain ⟨p,hp,pz⟩ := exists_mem_ne (by omega : 1 < #G.high) z
  have P := memH.mp hp
  have eq : G.high = {p,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,P,h.top]
    · simp [H,pz]
  have low {a} (k : ¬Endpt p z a) : G.deg a ≤ 2 := by
    by_contra ht
    have := memH.mpr (by omega : 3 ≤ G.deg a)
    exact k (by simpa [Endpt,eq] using this)
  have miss : ¬ G.adj x p := by
    intro f
    rcases either xz xw (by rintro rfl;omega) lx f with i | i
    · contradiction
    rw [i] at P; omega
  obtain ⟨a,b,c,d,e,f,g,r,s,t⟩ := h.sat.2 x p (by rintro rfl;omega) miss
  have big {v} (dv : 4 ≤ G.up x p v) : Endpt p z v := by
    by_contra u
    have := low u
    unfold up at dv
    split at dv <;> omega
  have C : G.up x p c < 4 := by
    by_contra! L
    exact noThree (big L) (big (L.trans r.2)) (big (L.trans (r.2.trans s.2))) t.cd t.ce t.de
  have lo {v} (dv : G.up x p v < 4) : G.deg v ≤ 2 ∧ v ≠ p := by
    have vp : v ≠ p := by intro i; rw [i,(G.raised _ _).2] at dv; omega
    exact ⟨low (not_or.mpr ⟨vp,by intro i; rw [i] at dv; have := G.up_ge x p z; omega⟩),vp⟩
  have Lc := lo C
  have Lb := lo (lt_of_le_of_lt g.2 C)
  have La := lo (lt_of_le_of_lt f.2 (lt_of_le_of_lt g.2 C))
  exact h.noLow (toOld f La.2 Lb.2) (toOld g Lb.2 Lc.2) t.ac La.1 Lb.1 Lc.1

lemma Near.topPair (h : G.Near z) (dz : 4 ≤ G.deg z) :
    ∃ x w, G.adj x z ∧ G.adj x w ∧ G.deg x ≤ 2 ∧ G.deg w ≤ 2 := by
  by_contra absent
  have sub : G.nbr z ⊆ G.ups z ∪ G.singles := by
    intro x hx
    have e := memN.mp hx
    by_cases g : 3 ≤ G.deg x
    · exact mem_union_left _ (memU.mpr ⟨g,e⟩)
    apply mem_union_right
    by_contra no
    obtain ⟨w,f,b⟩ := mate h.leafless (by omega : G.deg x ≤ 2) no
    exact absent ⟨x,w,G.sym e,f,by omega,b⟩
  have d := (card_le_card sub).trans (card_union_le _ _)
  rw [cardN] at d
  have D := h.smallCost h.leafless
  have B := h.budget (A := {z}) (singleton_subset_iff.mpr (memH.mpr h.top))
  simp only [sum_singleton,card_singleton] at B
  by_cases ex : 2 ≤ G.excess
  · omega
  have cap := G.deg_cap z
  have u := h.topBudget (fun x ne => by have := G.deg_pair ne; omega)
  omega

lemma Near.allAtTop (h : G.Near z) (dz : 4 ≤ G.deg z) (ex : G.excess ≤ 2) :
    (∀ y, 3 ≤ G.deg y → y ≠ z → G.adj y z) ∧ (∀ y, y ≠ z → G.deg y ≤ 3) := by
  obtain ⟨x,w,xz,xw,lx,lw⟩ := h.topPair dz
  have force (q) (ne : q ≠ z) (hq : 3 ≤ G.deg q) (sq : G.Sink q)
      (last : ∀ v, G.adj z v → v ≠ q → G.deg v < G.deg z) : False :=
    h.pairTest lx lw xw xz h.top hq sq ne.symm last (by intro; omega)
  have below (y) (ne : y ≠ z) : G.deg y ≤ 3 := by
    by_contra hy
    have yz := G.deg_pair ne
    have my : G.Maximal y := fun v => (h.max v).trans (by omega)
    apply force y ne (by omega) my.sink
    intro v f vy
    have vz := (ne_of f).symm
    by_cases vh : 3 ≤ G.deg v
    case neg => omega
    have sub : ({v,y,z} : Finset V) ⊆ G.high := by
      simp [insert_subset_iff,vh,show 3 ≤ G.deg y by omega,h.top]
    have m := sum_le_sum_of_subset (f := fun a => G.deg a - 3) sub
    rw [excessSum] at m
    simp [vy,vz,ne] at m
    omega
  refine ⟨?_,below⟩
  intro p hp ne
  by_contra miss
  have sq : G.Sink p := fun y e =>
    (below y (by rintro rfl; contradiction)).trans hp
  exact force p ne hp sq (fun v f _ => lt_of_le_of_lt (below v (ne_of f).symm) dz)

lemma Near.large (h : G.Near z) (n : 6 ≤ Fintype.card V) (dz : 4 ≤ G.deg z) :
    Fintype.card V = 9 ∧ G.edges = 11 := by
  have B := h.smallCost h.leafless
  have bal := h.balance
  have L := h.leafless
  have c := h.count
  have m := G.mass_split
  have ub := G.core_bound h.sat h.max h.top
  have cap := G.deg_cap z
  have ex : G.excess ≤ 2 := by omega
  obtain ⟨all,below⟩ := h.allAtTop dz ex
  have H : 2 ≤ #G.high := by
    have := card_pos.mpr (show G.high.Nonempty from ⟨z,memH.mpr h.top⟩)
    by_contra ht
    have one : G.high = {z} := by
      symm
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (memH.mpr h.top)) (by simp;omega)
    have eq : #G.singles = 0 := by
      by_contra no
      obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
      have := card_le_card (show G.ups v ⊆ G.high from fun y hy => memH.mpr (memU.mp hy).1)
      rw [(memS.mp hv).2] at this
      omega
    have t : G.mass = G.deg z := by simp [mass,one]
    have r : #G.high = 1 := by simp [one]
    have e : G.excess = 1 := by omega
    omega
  have lb : #G.high ≤ G.core.edges + 1 := by
    have j := h.topBudget (fun x ne => lt_of_le_of_lt (below x ne) dz)
    have i := card_le_card (show G.high.erase z ⊆ G.ups z by
      intro v hv
      obtain ⟨i,k⟩ := mem_erase.mp hv
      exact memU.mpr ⟨memH.mp k,G.sym (all _ (memH.mp k) i)⟩)
    rw [card_erase_of_mem (memH.mpr h.top)] at i
    omega
  have eq : G.excess = G.deg z - 3 := by
    rw [← excessSum, sum_eq_single z]
    · intro v _ ne
      exact Nat.sub_eq_zero_of_le (below v ne)
    · exact fun hz => (hz (memH.mpr h.top)).elim
  have d : G.excess = 1 := by
    by_contra t
    obtain ⟨x,w,xz,xw,lx,lw⟩ := h.topPair dz
    exact h.twoPeaks (by omega) (by omega) xz lx xw lw
  have h3 : #G.high = 3 := by
    by_contra t
    have h2 : #G.high = 2 := by omega
    omega
  have I : G.core.edges = 2 := by omega
  have one := h.star all H (by omega)
  have no : #G.singles = 0 := by
    by_contra hs
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hs)
    obtain ⟨p,hp,pz⟩ := exists_mem_ne (by rw [(memS.mp hu).2];omega : 1 < #(G.ups u)) z
    obtain ⟨cp,up⟩ := memU.mp hp
    have p0 := all p cp pz
    have uz : z ≠ u := by have := (memS.mp hu).1; rintro rfl; omega
    have dp := (below p pz).antisymm cp
    obtain ⟨v,pv,vz,vu,_⟩ := threeHits dp p0 (G.sym up) uz
    have lv := sole (one p cp pz) h.top p0 v pv vz
    have sv := h.noMix L dp h.max p0 (G.sym up) hu pv lv
    exact vu (card_le_one.mp (by omega : #G.singles ≤ 1) _ sv _ hu)
  omega

section Cubic
/-- The subcubic case, under the small defect hypothesis. -/
structure Sub (G : Graph V) (z : V) : Prop extends G.Near z where
  bound : ∀ x, G.deg x ≤ 3

lemma Sub.mx (h : G.Sub z) (hp : 3 ≤ G.deg p) : G.Maximal p :=
  fun x => (h.bound x).trans hp

lemma Sub.lowEnd (h : G.Sub z) (a3 : 3 ≤ G.deg a) (b3 : 3 ≤ G.deg b)
    (c3 : 3 ≤ G.deg c) (ab : G.adj a b) (bc : G.adj b c) (ac : a ≠ c)
    (xa : G.adj x a) (lx : G.deg x ≤ 2) : x ∈ G.singles := by
  by_contra no
  obtain ⟨w,xw,lw⟩ := mate h.toNear.leafless lx no
  have d2 := two xa xw (by rintro rfl;omega)
  exact h.sat.1 ⟨w,x,a,b,c,⟨G.sym xw,by omega⟩,⟨xa,by omega⟩,
    ⟨ab,(h.bound a).trans b3⟩,⟨bc,(h.bound b).trans c3⟩,
    (ne_of xw).symm,by rintro rfl;omega,by rintro rfl;omega,by rintro rfl;omega,
    ne_of xa,by rintro rfl;omega,by rintro rfl;omega,ne_of ab,ac,ne_of bc⟩

lemma Sub.fullEnd (h : G.Sub z) (a3 : 3 ≤ G.deg a) (b3 : 3 ≤ G.deg b)
    (c3 : 3 ≤ G.deg c) (d3 : 3 ≤ G.deg d) (ab : G.adj a b) (bc : G.adj b c)
    (cd : G.adj c d) (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) :
    3 ≤ #(G.ups a) := by
  have sub : G.nbr a ⊆ G.ups a := by
    intro x hx
    have ax := memN.mp hx
    refine memU.mpr ⟨?_,ax⟩
    by_contra lt
    exact h.sat.1 ⟨x,a,b,c,d,⟨G.sym ax,by omega⟩,⟨ab,(h.bound a).trans b3⟩,
      ⟨bc,(h.bound b).trans c3⟩,⟨cd,(h.bound c).trans d3⟩,(ne_of ax).symm,
      by rintro rfl;omega,by rintro rfl;omega,by rintro rfl;omega,ne_of ab,ac,ad,
      ne_of bc,bd,ne_of cd⟩
  exact a3.trans (by rw [← cardN];exact card_le_card sub)

lemma Sub.noFour (h : G.Sub z) (a3 : 3 ≤ G.deg a) (b3 : 3 ≤ G.deg b)
    (c3 : 3 ≤ G.deg c) (d3 : 3 ≤ G.deg d) (ab : G.adj a b) (bc : G.adj b c)
    (cd : G.adj c d) (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) : False := by
  have A := h.fullEnd a3 b3 c3 d3 ab bc cd ac ad bd
  have B := twoHigh a3 c3 ac (G.sym ab) bc
  have C := twoHigh b3 d3 bd (G.sym bc) cd
  have D := h.fullEnd d3 c3 b3 a3 (G.sym cd) (G.sym bc) (G.sym ab)
    bd.symm ad.symm ac.symm
  have i := h.toNear.budget (A := {a,b,c,d}) (by simp [insert_subset_iff,a3,b3,c3,d3])
  simp [ne_of ab,ac,ad,ne_of bc,bd,ne_of cd] at i
  have := h.toNear.smallCost h.toNear.leafless
  omega

end Cubic

/-- A triangle of highs cannot have a common single on any two
corners. Insert between that single and the opposite corner; the three
vertices other than the raised sink have no exits. -/
lemma Sub.noShared (h : G.Sub z)
    (pa : 3 ≤ G.deg p) (qa : 3 ≤ G.deg q) (ra : 3 ≤ G.deg r)
    (pq : G.adj p q) (pr : G.adj p r) (qr : G.adj q r)
    (lu : G.deg u ≤ 2) (up : G.adj u p) (uq : G.adj u q) : False := by
  have i := ne_of pq
  have j := ne_of pr
  have k := ne_of qr
  have pu := (ne_of up).symm
  have qu := (ne_of uq).symm
  have ru : r ≠ u := by rintro rfl;omega
  have P := threeN ((h.bound p).antisymm pa) pq pr (G.sym up) k qu ru
  have Q := threeN ((h.bound q).antisymm qa) (G.sym pq) qr (G.sym uq) j pu ru
  have miss : ¬G.adj u r := fun f => (either up uq i lu f).elim j.symm k.symm
  have lt : G.deg u < G.deg r := by omega
  have R := (h.mx ra).sink
  let S : Finset V := {p,q,u,r}
  have close {a b} (ha : a ∈ S) (ne : a ≠ r) (f : G.adj a b ∨ link u r a b) : b ∈ S := by
    rcases f with f | ⟨_,f⟩ | ⟨_,f⟩
    · simp [S,ne] at ha
      rcases ha with hp|hq|hu
      · subst a
        have m := memN.mpr f
        rw [P] at m
        simp [S] at m ⊢
        tauto
      · subst a
        have m := memN.mpr f
        rw [Q] at m
        simp [S] at m ⊢
        tauto
      · subst a
        have m := either up uq i lu f
        simp [S]; tauto
    · simp [S,f]
    · simp [S,f]
  obtain ⟨a,b,c,d,e,f,g,l,m,t,o⟩ := touch h.sat R ru.symm miss lt
  have br := terminal R lt g t.bc
  have cr := terminal R lt l t.cd
  have dr := terminal R lt m t.de
  have A : a ∈ S := by
    rcases o with ha|hb|hc|hd|he
    · simp [S,ha]
    · exact close (by simp [S,hb]) br (rev f.1)
    · exact close (close (by simp [S,hc]) cr (rev g.1)) br (rev f.1)
    · exact close (close (close (by simp [S,hd]) dr (rev l.1)) cr (rev g.1)) br (rev f.1)
    · have D := close (by simp [S,he]) (by rw [he];exact ru.symm : e ≠ r) (rev m.1)
      exact close (close (close D dr (rev l.1)) cr (rev g.1)) br (rev f.1)
  have B := close A (terminal R lt f t.ab) f.1
  have C := close B br g.1
  have D := close C cr l.1
  have E := close D dr m.1
  have T := card_le_card (show ({a,b,c,d,e} : Finset V) ⊆ S by
    simp [insert_subset_iff,A,B,C,D,E])
  simp [S,t.ab,t.ac,t.ad,t.ae,t.bc,t.bd,t.be,t.cd,t.ce,t.de,i,j,k,pu,qu,ru.symm] at T

lemma Sub.corner (h : G.Sub z)
    (pa : 3 ≤ G.deg p) (qa : 3 ≤ G.deg q) (ra : 3 ≤ G.deg r)
    (pq : G.adj p q) (pr : G.adj p r) (qr : G.adj q r) :
    ∃ x ∈ G.singles, G.adj x p := by
  obtain ⟨v,f,vq,vr,_⟩ := threeHits ((h.bound p).antisymm pa) pq pr (ne_of qr)
  have lo : G.deg v ≤ 2 := by
    by_contra ht
    exact h.noFour (by omega) pa qa ra (G.sym f) pq qr vq vr (ne_of pr)
  exact ⟨v,h.lowEnd pa qa ra pq qr (ne_of pr) (G.sym f) lo,G.sym f⟩

lemma Sub.noTriangle (h : G.Sub z)
    (pa : 3 ≤ G.deg p) (qa : 3 ≤ G.deg q) (ra : 3 ≤ G.deg r)
    (pq : G.adj p q) (pr : G.adj p r) (qr : G.adj q r) : False := by
  obtain ⟨x,hx,xp⟩ := h.corner pa qa ra pq pr qr
  obtain ⟨y,hy,yq⟩ := h.corner qa pa ra (G.sym pq) qr pr
  obtain ⟨w,hw,wr⟩ := h.corner ra pa qa (G.sym pr) (G.sym qr) pq
  have xy : x ≠ y := by rintro rfl; exact h.noShared pa qa ra pq pr qr (memS.mp hx).1 xp yq
  have xw : x ≠ w := by
    rintro rfl
    exact h.noShared pa ra qa pr pq (G.sym qr) (memS.mp hx).1 xp wr
  have yw : y ≠ w := by
    rintro rfl
    exact h.noShared qa ra pa qr (G.sym pq) (G.sym pr) (memS.mp hy).1 yq wr
  have l := card_le_card (show ({x,y,w} : Finset V) ⊆ G.singles by
    simp only [insert_subset_iff,singleton_subset_iff,hx,hy,hw,and_self])
  simp [xy,xw,yw] at l
  have i := ne_of pq
  have j := ne_of pr
  have k := ne_of qr
  have b := h.toNear.budget (A := {p,q,r}) (by simp [insert_subset_iff,pa,qa,ra])
  simp [i,j,k] at b
  have := h.toNear.smallCost h.toNear.leafless
  have := twoHigh qa ra k pq pr
  have := twoHigh pa ra j (G.sym pq) qr
  have := twoHigh pa qa i (G.sym pr) (G.sym qr)
  omega

/-- In a star of at least two edges in the high graph, an outer
vertex has only single low neighbours. -/
lemma Sub.outer (h : G.Sub z) (px : 3 ≤ G.deg p) (mu : 2 ≤ #(G.ups p))
    (qa : 3 ≤ G.deg q) (pq : G.adj p q)
    (qu : G.adj q u) (ne : u ≠ p) : u ∈ G.singles := by
  obtain ⟨r,hr,rq⟩ := exists_mem_ne mu q
  obtain ⟨ra,pr⟩ := memU.mp hr
  have lu : G.deg u ≤ 2 := by
    by_contra ht
    by_cases eq : u = r
    · subst u; exact h.noTriangle px qa ra pq pr qu
    exact h.noFour (by omega) qa px ra (G.sym qu) (G.sym pq) pr ne eq rq.symm
  exact h.lowEnd qa px ra (G.sym pq) pr rq.symm (G.sym qu) lu

lemma Sub.outerCount (h : G.Sub z) (pa : 3 ≤ G.deg p) (mu : 2 ≤ #(G.ups p))
    (qa : 3 ≤ G.deg q) (pq : G.adj p q) : #(G.ups q) = 1 := by
  have eq : G.ups q = {p} := by
    ext x
    simp only [memU,mem_singleton]
    constructor
    · rintro ⟨high,f⟩
      by_contra ne
      have := (memS.mp (h.outer pa mu qa pq f ne)).1
      omega
    · rintro rfl; exact ⟨pa,G.sym pq⟩
  rw [eq,card_singleton]

lemma Sub.irregularDead (h : G.Sub z) (px : 3 ≤ G.deg p) (irr : #(G.ups p) ≠ 1) :
    G.Dead p := by
  apply h.toNear.dead
  intro q qa pq
  have l := card_pos.mpr (show (G.ups p).Nonempty from ⟨q,memU.mpr ⟨qa,pq⟩⟩)
  exact fun _ => h.outer px (by omega) qa pq

lemma Sub.others (h : G.Sub z) (px : 3 ≤ G.deg p) (irr : #(G.ups p) ≠ 1)
    (qa : 3 ≤ G.deg q) (ne : p ≠ q) : #(G.ups q) = 1 := by
  by_contra iq
  have pq := dead_clique h.sat (h.mx px) (h.mx qa) (h.irregularDead px irr)
    (h.irregularDead qa iq) ne
  have l := card_pos.mpr (show (G.ups p).Nonempty from ⟨q,memU.mpr ⟨qa,pq⟩⟩)
  exact iq (h.outerCount px (by omega) qa pq)

lemma Sub.starCost (h : G.Sub z) (px : 3 ≤ G.deg p) (mu : 3 ≤ #(G.ups p)) :
    3 ≤ #G.singles := by
  by_contra ht
  have eq (q) (hq : q ∈ G.ups p) : (G.nbr q).erase p = G.singles := by
    obtain ⟨qa,pq⟩ := memU.mp hq
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨ne,f⟩ := mem_erase.mp hu
      exact h.outer px (by omega) qa pq (memN.mp f) ne
    rw [card_erase_of_mem (memN.mpr (G.sym pq)),cardN]
    omega
  obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < #(G.ups p))
  have card : #G.singles = 2 := by
    obtain ⟨qa,pq⟩ := memU.mp hq
    rw [← eq _ hq,card_erase_of_mem (memN.mpr (G.sym pq)),cardN,(h.bound q).antisymm qa]
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < #G.singles)
  have s : G.ups p ⊆ G.nbr u := by
    intro x hx
    have := hu
    rw [← eq x hx] at this
    exact memN.mpr (G.sym (memN.mp (mem_erase.mp this).2))
  have t := card_le_card s
  rw [cardN] at t
  have := (memS.mp hu).1
  omega

lemma Sub.zero (h : G.Sub z) : G.excess = 0 := by
  rw [← excessSum]
  exact sum_eq_zero fun x _ => Nat.sub_eq_zero_of_le (h.bound x)

lemma Sub.matching (h : G.Sub z) (px : 3 ≤ G.deg p) : #(G.ups p) = 1 := by
  by_contra no
  have eq : #G.high - 1 + #(G.ups p) = 2 * G.core.edges := by
    have i : (∑ x ∈ G.high.erase p, #(G.ups x)) = #(G.high.erase p) := by
      rw [card_eq_sum_ones (s := G.high.erase p)]
      apply sum_congr rfl
      intro q hq
      obtain ⟨ne,qa⟩ := mem_erase.mp hq
      exact h.others px no (memH.mp qa) ne.symm
    rw [← coreSum,← sum_erase_add _ _ (memH.mpr px),i,card_erase_of_mem (memH.mpr px)]
  have gp := card_pos.mpr (show G.high.Nonempty from ⟨_,memH.mpr px⟩)
  have t := h.toNear.balance
  have l := h.toNear.leafless
  have e := h.zero
  have c := h.toNear.smallCost l
  have k : 3 ≤ #(G.ups p) := by
    by_contra lt
    have u : #(G.ups p) = 0 ∨ #(G.ups p) = 2 := by omega
    omega
  have := h.starCost px k
  omega

/-- Two highs incident with singles must be each other's matched partners:
their partners are both dead, hence coincide or are adjacent. -/
lemma Sub.partnerDead (h : G.Sub z) (pa : 3 ≤ G.deg p) (qa : 3 ≤ G.deg q)
    (pq : G.adj p q) (pu : G.adj p u) (su : u ∈ G.singles) : G.Dead q := by
  apply h.toNear.dead
  intro r ra qr x rx ne
  have eq : r = p := card_le_one.mp (h.matching qa).le _
    (memU.mpr ⟨ra,qr⟩) _ (memU.mpr ⟨pa,G.sym pq⟩)
  subst r
  exact h.toNear.noMix h.toNear.leafless ((h.bound p).antisymm pa) (h.mx qa) pq pu su
    rx (sole (h.matching pa) qa pq _ rx ne)

lemma Sub.mates (h : G.Sub z) (pa : 3 ≤ G.deg p) (qa : 3 ≤ G.deg q) (ne : p ≠ q)
    (pu : G.adj p u) (qv : G.adj q v) (su : u ∈ G.singles) (sv : v ∈ G.singles) :
    G.adj p q := by
  obtain ⟨r,er⟩ := card_eq_one.mp (h.matching pa)
  obtain ⟨s,es⟩ := card_eq_one.mp (h.matching qa)
  obtain ⟨ra,pr⟩ := memU.mp (show r ∈ G.ups p by simp only [er,mem_singleton])
  obtain ⟨sa,qs⟩ := memU.mp (show s ∈ G.ups q by simp only [es,mem_singleton])
  have rs : r ≠ s := by
    rintro rfl
    have := twoHigh pa qa ne (G.sym pr) (G.sym qs)
    have := h.matching ra;omega
  have f := dead_clique h.sat (h.mx ra) (h.mx sa) (h.partnerDead pa ra pr pu su)
    (h.partnerDead qa sa qs qv sv) rs
  have sp := card_le_one.mp (h.matching ra).le _ (memU.mpr ⟨sa,f⟩)
    _ (memU.mpr ⟨pa,G.sym pr⟩)
  rw [← sp]
  exact G.sym qs

lemma Sub.noSingles (h : G.Sub z) : #G.singles = 0 := by
  by_contra ht
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
  obtain ⟨lu,cu⟩ := memS.mp hu
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp cu
  obtain ⟨pa,up⟩ := memU.mp (show p ∈ G.ups u by rw [eq];simp)
  obtain ⟨qa,uq⟩ := memU.mp (show q ∈ G.ups u by rw [eq];simp)
  have pq := h.mates pa qa ne (G.sym up) (G.sym uq) hu hu
  have p3 := (h.bound p).antisymm pa
  have qu := (ne_of uq).symm
  have pu := (ne_of up).symm
  obtain ⟨v,pv,vq,vu,P⟩ := threeHits p3 pq (G.sym up) qu
  have lv := sole (h.matching pa) qa pq v pv vq
  have hv := h.toNear.noMix h.toNear.leafless p3 (h.mx qa) pq (G.sym up) hu pv lv
  have sub : G.ups v ⊆ ({p,q} : Finset V) := by
    intro w hw
    obtain ⟨wa,vw⟩ := memU.mp hw
    by_cases wp : w = p
    · simp [wp]
    have pw := h.mates pa wa (Ne.symm wp) (G.sym up) (G.sym vw) hu hv
    have e := card_le_one.mp (h.matching pa).le _ (memU.mpr ⟨wa,pw⟩) _ (memU.mpr ⟨qa,pq⟩)
    simp [e]
  have vq' : G.adj v q := by
    have e := eq_of_subset_of_card_le sub (by rw [(memS.mp hv).2];simp [ne])
    exact (memU.mp (show q ∈ G.ups v by rw [e];simp)).2
  have vp := (ne_of pv).symm
  have Q := threeN ((h.bound q).antisymm qa) (G.sym pq) (G.sym uq) (G.sym vq') pu
    vp.symm vu.symm
  have miss : ¬G.adj v u := by intro f; have := singleHigh hv f;omega
  refine small h.sat {p,q,u,v} (by simp [ne,pu,qu,vp.symm,vq.symm,vu.symm])
    ?_ (by simp) (by simp) vu miss
  intro a ha b f
  simp only [mem_insert,mem_singleton] at ha ⊢
  rcases ha with hp|hq|hx|hy
  · subst a
    have := memN.mpr f
    simp [P] at this
    tauto
  · subst a
    have := memN.mpr f
    simp [Q] at this
    tauto
  · subst a
    have := either up uq ne lu f
    tauto
  · subst a
    have := either (G.sym pv) vq' ne lv f
    tauto

lemma Sub.tight (h : G.Sub z) : 6 * G.edges = 7 * Fintype.card V := by
  have i : 2 * G.core.edges = #G.high := by
    rw [← coreSum,card_eq_sum_ones (s := G.high)]
    exact sum_congr rfl fun x hx => h.matching (memH.mp hx)
  have := h.toNear.leafless
  have := h.toNear.balance
  have := h.toNear.count
  have := h.zero
  have := h.noSingles
  have := G.mass_split
  omega

/-- Only the 11-edge graph order can intervene between defects zero
and five, on orders ≥ 6. -/
theorem gap_six (sat : G.Saturated) (n : 6 ≤ Fintype.card V) :
    6 * G.edges = 7 * Fintype.card V ∨
    (Fintype.card V = 9 ∧ G.edges = 11) ∨
    7 * Fintype.card V + 5 ≤ 6 * G.edges := by
  by_cases cap : 7 * Fintype.card V + 5 ≤ 6 * G.edges
  · exact .inr (.inr cap)
  obtain ⟨z,m⟩ := G.maximum (by omega)
  have h : G.Near z := ⟨sat,by omega,m,maxHigh sat (by omega) m, by omega⟩
  by_cases d : 4 ≤ G.deg z
  · exact .inr (.inl (h.large n d))
  exact .inl (Sub.tight (G := G) (z := z) ⟨h,fun x => (m x).trans (by omega)⟩)

section Five

/-- A direct kernel check for order five. There are ten independent
upper-triangle entries. Sort by degree for symmetry reduction. The checker uses only scan_iff and the original
insertion semantics. -/
def fiveTable (a b c d e f g h i j : Bool) (x y : Fin 5) : Bool :=
  match x.val, y.val with
  | 0,1 => a
  | 0,2 => b
  | 0,3 => c
  | 0,4 => d
  | 1,2 => e
  | 1,3 => f
  | 1,4 => g
  | 2,3 => h
  | 2,4 => i
  | 3,4 => j
  | _,_ => false

def fiveGraph (a b c d e f g h i j : Bool) : Graph (Fin 5) where
  adj x y := fiveTable a b c d e f g h i j x y || fiveTable a b c d e f g h i j y x
  sym := by intro x y; rw [Bool.or_comm];exact id
  irr := by intro x; fin_cases x <;> exact Bool.false_ne_true

omit [Fintype V] [DecidableEq V] in
lemma graph_eq {A B : Graph V} (h : ∀ x y, A.adj x y = B.adj x y) : A = B := by
  cases A
  cases B
  congr
  exact funext fun _ => funext (h _)

omit [Fintype V] [DecidableEq V] in
lemma symmetric (A : Graph V) (x y : V) : A.adj x y = A.adj y x :=
  Bool.eq_iff_iff.mpr ⟨A.sym,A.sym⟩

lemma represent (A : Graph (Fin 5)) :
    fiveGraph (A.adj 0 1) (A.adj 0 2) (A.adj 0 3) (A.adj 0 4)
      (A.adj 1 2) (A.adj 1 3) (A.adj 1 4) (A.adj 2 3) (A.adj 2 4) (A.adj 3 4) = A := by
  apply graph_eq
  intro x y
  fin_cases x <;> fin_cases y <;>
    first
    | exact (Bool.eq_false_iff.mpr (A.irr _)).symm
    | exact Bool.or_false _
    | exact (Bool.false_or _).trans (A.symmetric _ _)

lemma satCert (s : G.Saturated) (xs : List V) (all : ∀ x, x ∈ xs) :
    G.certify xs G.edges := by
  have n : ¬scan xs G.step := mt (scan_iff xs all _).mp s.1
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,
    all,true_implies,Bool.or_eq_true]
  refine ⟨⟨trivial,Bool.eq_false_iff.mpr n⟩,?_⟩
  intro x y
  by_cases ne : x = y
  · exact .inl (.inl ne)
  by_cases e : G.adj x y
  · exact .inl (.inr e)
  exact .inr ((scan_iff xs all _).mpr (s.2 x y ne e))

def sorted5 (A : Graph (Fin 5)) : Bool :=
  decide (A.deg 0 ≤ A.deg 1 ∧ A.deg 1 ≤ A.deg 2 ∧ A.deg 2 ≤ A.deg 3 ∧ A.deg 3 ≤ A.deg 4)

def fiveCheck (A : Graph (Fin 5)) : Bool :=
  !sorted5 A || decide (9 ≤ A.edges) || !A.certify (List.finRange 5) A.edges

set_option maxHeartbeats 1500000 in
lemma checkedFive : ∀ a b c d e f g h i j, fiveCheck (fiveGraph a b c d e f g h i j) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide +kernel

lemma five_sorted (A : Graph (Fin 5)) (sat : A.Saturated) (s : Monotone A.deg) : 9 ≤ A.edges := by
  have h : fiveCheck A := by
    rw [← represent A]
    exact checkedFive _ _ _ _ _ _ _ _ _ _
  have cert := satCert sat (List.finRange 5) (by decide +kernel)
  have good : sorted5 A := decide_eq_true
    ⟨s (by decide : (0 : Fin 5) ≤ 1),s (by decide : (1 : Fin 5) ≤ 2),
     s (by decide : (2 : Fin 5) ≤ 3),s (by decide : (3 : Fin 5) ≤ 4)⟩
  simpa [fiveCheck,cert,good] using h

end Five

section Relabel
variable {W : Type} [Fintype W] [DecidableEq W]

def relabel (G : Graph V) (f : V ≃ W) : Graph W where
  adj x y := G.adj (f.symm x) (f.symm y)
  sym := by intro x y h; exact G.sym h
  irr := fun _ => G.irr _

omit [DecidableEq V] [DecidableEq W] in
lemma relabel_deg (G : Graph V) (f : V ≃ W) (x : V) :
    (G.relabel f).deg (f x) = G.deg x := by
  symm
  apply Fintype.sum_equiv f
  intro y
  simp [relabel]

omit [DecidableEq V] [DecidableEq W] in
lemma relabel_edges (G : Graph V) (f : V ≃ W) : (G.relabel f).edges = G.edges := by
  unfold edges
  congr 1
  symm
  exact Fintype.sum_equiv f _ _ fun x => (G.relabel_deg f x).symm

lemma relabel_sat (sat : G.Saturated) (f : V ≃ W) : (G.relabel f).Saturated := by
  constructor
  · intro h
    apply sat.1
    apply send f.symm f.symm.injective _ h
    intro x y e
    have d (w) : G.deg (f.symm w) = (G.relabel f).deg w := by
      rw [← relabel_deg G f (f.symm w), f.apply_symm_apply]
    exact ⟨e.1,by rw [d,d]; exact e.2⟩
  intro a b
  obtain ⟨x,rfl⟩ := f.surjective a
  obtain ⟨y,rfl⟩ := f.surjective b
  intro ne miss
  exact transfer f f.injective (by intro i j h; simpa [relabel] using h) (G.relabel_deg f)
    (sat.2 x y (fun e => ne (congrArg _ e)) (by simpa [relabel] using miss))

lemma five_lower (A : Graph (Fin 5)) (sat : A.Saturated) : 9 ≤ A.edges := by
  let f := (Tuple.sort A.deg).symm
  have eq : (A.relabel f).deg = A.deg ∘ Tuple.sort A.deg := by
    funext x
    have := A.relabel_deg f (f.symm x)
    rw [f.apply_symm_apply] at this
    exact this
  rw [← A.relabel_edges f]
  exact five_sorted _ (relabel_sat sat f) (by rw [eq]; exact Tuple.monotone_sort A.deg)

end Relabel

theorem orderFive (sat : G.Saturated) (n : Fintype.card V = 5) : 9 ≤ G.edges := by
  let f := Fintype.equivFinOfCardEq n
  rw [← G.relabel_edges f]
  exact five_lower _ (relabel_sat sat f)

/-- Small-defect gap, valid for every admissible graph and n ≥ 5. -/
theorem defect_gap (sat : G.Saturated) (n : 5 ≤ Fintype.card V) :
    6 * G.edges = 7 * Fintype.card V ∨
    (Fintype.card V = 9 ∧ G.edges = 11) ∨
    7 * Fintype.card V + 5 ≤ 6 * G.edges := by
  by_cases t : 6 ≤ Fintype.card V
  · exact gap_six sat t
  have := orderFive sat (by omega)
  omega

lemma orderFive_upper : Feasible 5 9 := by
  let A : Graph (Fin 5) := block (fun x => match x with
    | 0 => [1,2,3,4]
    | 1 => [0,2,3,4]
    | 2 => [0,1,3,4]
    | 3 => [0,1,2]
    | 4 => [0,1,2]
    | _ => []) (by decide +kernel)
  exact ⟨Fin 5,_,_,A,Fintype.card_fin _,certified (List.finRange 5)
    (by decide +kernel) 9 (by unfold A; decide +kernel)⟩

omit [DecidableEq V] in
lemma no_five_small (n : Fintype.card V < 5) (p : V → V → Prop) : ¬HasFive p := by
  classical
  rintro ⟨a,b,c,d,e,_,_,_,_,t⟩
  have h := card_le_univ ({a,b,c,d,e} : Finset V)
  simp [t.ab,t.ac,t.ad,t.ae,t.bc,t.bd,t.be,t.cd,t.ce,t.de] at h
  omega

lemma complete_size (full : ∀ a b, a ≠ b → G.adj a b) :
    G.edges = Fintype.card V * (Fintype.card V - 1) / 2 := by
  have d (x : V) : G.deg x = Fintype.card V - 1 := by
    have e : G.nbr x = univ.erase x := by
      ext y
      simp only [memN,mem_erase,mem_univ,and_true]
      exact ⟨fun h => (ne_of h).symm,fun h => full _ _ (Ne.symm h)⟩
    rw [← cardN,e,card_erase_of_mem (mem_univ _),card_univ]
  simp [edges,d]

lemma small_minimum (n : ℕ) (hn : n < 5) : Minimum n (n * (n-1) / 2) := by
  constructor
  · let A : Graph (Fin n) :=
      ⟨fun x y => decide (x ≠ y), by intro x y; simp [ne_comm], by intro x; simp⟩
    have full : ∀ x y, x ≠ y → A.adj x y := by intro x y e; simpa [A] using e
    refine ⟨Fin n,inferInstance,inferInstance,A,Fintype.card_fin _,?_,no_five_small (by simpa using hn) _,
      fun x y e miss => (miss (full x y e)).elim⟩
    simpa using complete_size full
  rintro m ⟨W,_,_,A,t,e,s⟩
  have full : ∀ x y, x ≠ y → A.adj x y := by
    intro x y ne
    by_contra miss
    exact no_five_small (by omega) _ (s.2 x y ne miss)
  rw [← e,complete_size full,t]

/-- Caro–Lauri–Zarb's h(n,5). On writing n = 6j + r for n ≥ 6
this is 7j plus 0,2,4,5,6,7 respectively, except at 9. -/
def exactValue (n : ℕ) :=
  if n < 5 then n * (n-1) / 2 else if n = 5 then 9 else target n

theorem exact_minimum (n : ℕ) : Minimum n (exactValue n) := by
  unfold exactValue
  split
  · exact small_minimum _ ‹_›
  split
  · subst n
    refine ⟨orderFive_upper,?_⟩
    rintro m ⟨W,_,_,A,t,e,s⟩
    rw [← e]
    exact orderFive s t
  refine ⟨upper n (by omega),?_⟩
  rintro m ⟨W,_,_,A,t,e,s⟩
  have gap := defect_gap s (by omega)
  unfold target
  split_ifs <;> omega

/-- Explicit residue classes, with the single exceptional order. -/
theorem exact_residues (j r : ℕ) (hj : 1 ≤ j) (hr : r < 6) :
    Minimum (6*j+r) (if 6*j+r = 9 then 11 else 7*j +
      (if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 4
        else if r = 3 then 5 else if r = 4 then 6 else 7)) := by
  convert exact_minimum (6*j+r) using 1
  unfold exactValue target
  split_ifs <;> omega

theorem atFive : Minimum 5 9 := exact_minimum 5
theorem atNine : Minimum 9 11 := exact_minimum 9

end DegreeMonotoneSaturationFive.Graph
