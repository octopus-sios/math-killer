import Conjectures.BinderVecchiRefinedHodgeRoots.Double
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.GCongr

/-! Upper counts via possibly redundant covers. -/
namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {A B : Type} {n m : ℕ}

def Cost (P : A → Prop) (n : ℕ) :=
  ∃ S : Finset A, S.card ≤ n ∧ ∀ x, P x → x ∈ S

theorem Cost.weaken {P Q : A → Prop} (h : Cost P n) (le : n ≤ m)
    (imp : ∀ x, Q x → P x) : Cost Q m := by
  obtain ⟨S,u,k⟩ := h
  exact ⟨S,u.trans le,fun x q => k x (imp x q)⟩

theorem Cost.both {P Q : A → Prop} (h : Cost P n) (k : Cost Q m) :
    Cost (fun x => P x ∨ Q x) (n+m) := by
  obtain ⟨S,u,i⟩ := h
  obtain ⟨T,v,j⟩ := k
  exact ⟨S ∪ T,(Finset.card_union_le ..).trans (Nat.add_le_add u v),
    fun x t => Finset.mem_union.mpr (t.imp (i x) (j x))⟩

theorem Cost.map {P : A → Prop} (h : Cost P n) (g : A → B) :
    Cost (fun y => ∃ x, P x ∧ y = g x) n := by
  obtain ⟨S,u,i⟩ := h
  exact ⟨S.image g,Finset.card_image_le.trans u,
    by rintro _ ⟨x,p,rfl⟩; exact Finset.mem_image_of_mem _ (i x p)⟩

theorem Cost.bind {P : A → Prop} (h : Cost P n) {R : A → B → Prop}
    (k : ∀ x, P x → Cost (R x) m) :
    Cost (fun y => ∃ x, P x ∧ R x y) (n*m) := by
  have t (x : A) : ∃ T : Finset B, T.card ≤ m ∧ ∀ y, P x → R x y → y ∈ T := by
    by_cases e : P x
    · obtain ⟨T,u,i⟩ := k x e
      exact ⟨T,u,fun y _ => i y⟩
    exact ⟨∅,by simp,fun _ a => (e a).elim⟩
  choose T u i using t
  obtain ⟨S,v,j⟩ := h
  refine ⟨S.biUnion T,?_,?_⟩
  · calc
      _ ≤ ∑ x ∈ S, (T x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, m := Finset.sum_le_sum (fun x _ => u x)
      _ = S.card*m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ v
  rintro y ⟨x,p,q⟩
  exact Finset.mem_biUnion.mpr ⟨x,j x p,i x y p q⟩

theorem oneCost (x : A) : Cost (fun y => y = x) 1 :=
  ⟨{x},by simp,by simp⟩
theorem allCost (A : Type) [Fintype A] : Cost (fun _ : A => True) (Fintype.card A) :=
  ⟨Finset.univ,by simp,by simp⟩

theorem Cost.card {P : A → Prop} (h : Cost P n) [Fintype {x // P x}] :
    Fintype.card {x // P x} ≤ n := by
  obtain ⟨S,u,i⟩ := h
  let g : {x // P x} → S := fun x => ⟨x.val,i _ x.property⟩
  exact (Fintype.card_le_of_injective g (fun x y e =>
    Subtype.ext (congrArg (fun z : S => z.val) e))).trans (by simpa using u)

open Polynomial
variable {K : Type} [Field K] {p : ℕ}

theorem rootCost (hp : 1 < p) (a b : K) :
    Cost (fun x : K => x^p = a*x+b) p := by
  let g : K[X] := C a*X+C b
  have d : g.natDegree ≤ 1 := by
    unfold g
    apply (natDegree_add_le ..).trans
    apply max_le
    · exact (natDegree_mul_le.trans (by simp))
    · simp
  have e : (X^p-g).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using d.trans_lt hp),
      natDegree_X_pow]
  refine ⟨(X^p-g).roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans e.le), ?_⟩
  intro x t
  rw [Multiset.mem_toFinset, mem_roots (by
    intro z; rw [z,natDegree_zero] at e; omega)]
  simp [IsRoot,g,t]

def Beam (f : K →+* K) (B : Set K) := ∃ x z, x ≠ z ∧ B = through f x z

theorem beamCost (hp : 1 < p) {f : K →+* K} (pow : ∀ x, f x = x^p)
    (inv : ∀ x, f (f x) = x) : Cost (Beam f) ((p+1)*p) := by
  have dir : Cost (fun s : K => f s*s = 1) (p+1) := by
    apply (rootCost (K := K) (p := p+1) (by omega) 0 1).weaken le_rfl
    intro s h
    simpa [pow,pow_succ] using h
  have ch (s : K) : Cost (fun B => ∃ t, f t = -f s*t ∧ B = base f s t) p := by
    apply ((rootCost hp (-f s) 0).map (base f s)).weaken le_rfl
    rintro B ⟨t,h,rfl⟩
    exact ⟨t,by simpa [pow] using h,rfl⟩
  apply (dir.bind (R := fun s B => ∃ t, f t = -f s*t ∧ B = base f s t)
    (fun s _ => ch s)).weaken le_rfl
  rintro B ⟨x,z,h,rfl⟩
  let s := slope f x z
  have e : f s*s = 1 := by
    have d := sub_ne_zero.mpr h.symm
    have g : f z - f x ≠ 0 := sub_ne_zero.mpr (f.injective.ne h.symm)
    dsimp [s,slope]
    rw [map_div₀,map_sub,map_sub,inv,inv]
    field_simp
  refine ⟨s,e,f x-s*x,?_,rfl⟩
  rw [map_sub,map_mul,inv]
  linear_combination -x * e

variable (f : K →+* K)

theorem graph_line {a b c x z : K} (h : x ≠ z) :
    joinLine (Plane f) (ord x (a+b*x+c*f x)) (ord z (a+b*z+c*f z)) =
    wall (through f x z) ∩ graph f a b c := by
  apply Subset.antisymm
  · obtain ⟨l,r⟩ := on_through f h
    exact fun _ w => ⟨w _ (.wallP x z h) (by simp [l]) (by simp [r]),
      w _ (.graphP ..) (by simp) (by simp)⟩
  rintro (_ | d) ⟨m,n⟩ H t l r
  · rename_i v
    obtain ⟨u,y⟩ := v
    change ord u y ∈ H
    obtain ⟨A,B,hx,hz⟩ := interp h (a+b*x+c*f x) (a+b*z+c*f z)
    have k : ord u y ∈ graph f a b c := n
    have d : u ∈ through f x z := (ord_wall ..).mp m
    rw [hx] at l
    rw [hz] at r
    have g := pencil f h A B _ (.graphP a b c)
      (by simp [hx]) (by simp [hz])
    rcases g with g | ⟨v,g⟩
    · exact (tip_wall c _ (g ▸ (show tip c ∈ graph f a b c by simp))).elim
    rw [g,sheet_eq] at k
    unfold through base at d
    rw [mem_setOf_eq] at d
    rcases pencil f h A B H t l r with rfl | ⟨w,rfl⟩
    · exact m
    rw [sheet_eq]
    rw [d,sub_self,mul_zero] at k ⊢
    exact k
  exact (tip_wall d _ m).elim

theorem fiber_line {x y w : K} (h : y ≠ w) :
    joinLine (Plane f) (ord x y) (ord x w) = wall {x} := by
  apply Subset.antisymm
  · intro u k
    have g (c : K) : u ∈ stack x c := k _ (.stackP ..) (by simp) (by simp)
    rcases u with ⟨z,t⟩ | b
    · exact (ord_wall ..).mpr ((ord_stack ..).mp (g 0))
    exact False.elim (by simpa using (tip_stack ..).mp (g (b+1)))
  rintro _ ⟨z,hz,t,rfl⟩ H p l r
  obtain rfl : z = x := hz
  rcases vertical f h H p l r with ⟨_,_,rfl,m⟩ | ⟨_,rfl⟩ <;> simp_all

theorem graph_lines {a b c : K} {L : Set (Pt K)}
    (l : IsLine (Plane f) L) (s : L ⊆ graph f a b c) :
    (∃ B, Beam f B ∧ L = wall B ∩ graph f a b c) ∨
    ∃ x, L = joinLine (Plane f) (tip c) (ord x (a+b*x+c*f x)) := by
  obtain ⟨u,v,h,rfl⟩ := l
  have j := s (jl _ u v)
  have k := s (jr _ u v)
  rcases j with e | ⟨x,e⟩ <;> rcases k with d | ⟨z,d⟩ <;> subst u v
  · contradiction
  · exact .inr ⟨z,rfl⟩
  · exact .inr ⟨x,by ext; simp [joinLine]; tauto⟩
  · have g : x ≠ z := by intro e; subst z; contradiction
    exact .inl ⟨_,⟨x,z,g,rfl⟩,graph_line f g⟩

theorem wall_lines {B : Set K} (m : Beam f B) {L : Set (Pt K)}
    (l : IsLine (Plane f) L) (s : L ⊆ wall B) :
    (∃ x, L = wall {x}) ∨ ∃ v : K × K, L = wall B ∩ graph f v.1 v.2 0 := by
  obtain ⟨u,v,h,rfl⟩ := l
  obtain ⟨x,hx,y,rfl⟩ := s (jl _ u v)
  obtain ⟨z,hz,w,rfl⟩ := s (jr (Plane f) (ord x y) v)
  by_cases e : x = z
  · subst z
    exact .inl ⟨x,fiber_line f (by intro k; subst w; contradiction)⟩
  obtain ⟨a,b,rfl,rfl⟩ := interp e y w
  obtain ⟨u,v,_,rfl⟩ := m
  exact .inr ⟨(a,b),by simpa [through_unique f e hx hz] using
    (graph_line f (a := a) (b := b) (c := 0) e)⟩

def Below (H : Set (Pt K)) (L : Set (Pt K)) :=
  L = ∅ ∨ L = H ∨ (∃ x ∈ H, L = {x}) ∨ IsLine (Plane f) L ∧ L ⊆ H

theorem belowCost {H : Set (Pt K)} (h : Cost (· ∈ H) m)
    (l : Cost (fun L => IsLine (Plane f) L ∧ L ⊆ H) n) :
    Cost (Below f H) (1+(1+(m+n))) :=
  (oneCost ∅).both ((oneCost H).both ((h.map (fun x => ({x} : Set (Pt K)))).both l))

theorem smallBelow {H : Set (Pt K)} (h : Cost (· ∈ H) m) :
    Cost (Below f H) (1+(1+(m+m*m))) := by
  apply belowCost f h
  apply (h.bind (R := fun x L => ∃ y ∈ H, L = joinLine (Plane f) x y)
    (fun x _ => h.map (joinLine (Plane f) x))).weaken le_rfl
  rintro L ⟨⟨x,y,_,rfl⟩,s⟩
  exact ⟨x,s (jl (Plane f) x y),y,s (jr (Plane f) x y),rfl⟩

def Inc (V : Set (Pt K) × Set (Pt K)) := Plane f V.2 ∧ Below f V.2 V.1

theorem incCost [Fintype K] (hp : 1 < p) (hk : Fintype.card K = p^2)
    (hb : Cost (Beam f) ((p+1)*p)) : Cost (Inc f) (100*p^8) := by
  have U := allCost K
  rw [hk] at U
  have V := allCost (K × K)
  rw [Fintype.card_prod,hk] at V
  have W := allCost (K × K × K)
  rw [Fintype.card_prod,Fintype.card_prod,hk] at W
  have aux {ι : Type} {P : ι → Prop} {g : ι → Set (Pt K)} {a b}
      (c : Cost P a) (d : ∀ i, P i → Cost (Below f (g i)) b) :
      Cost (fun v : Set (Pt K) × Set (Pt K) =>
        ∃ i, P i ∧ ∃ x, Below f (g i) x ∧ v = (x,g i)) (a*b) :=
    c.bind (fun i h => (d i h).map (fun x => (x,g i)))
  have cw (B : Set K) (m : Beam f B) :
      Cost (Below f (wall B)) (1+(1+(p^2*p^2+(p^2+p^2*p^2)))) := by
    apply belowCost
    · apply (V.map (fun v => ord v.1 v.2)).weaken le_rfl
      rintro _ ⟨x,_,y,rfl⟩; exact ⟨(x,y),trivial,rfl⟩
    apply ((U.map (fun x => wall {x})).both
      (V.map (fun v => wall B ∩ graph f v.1 v.2 0))).weaken le_rfl
    rintro L ⟨l,s⟩
    simpa using wall_lines f m l s
  have cg (v : K × K × K) (_ : True) :
      Cost (Below f (graph f v.1 v.2.1 v.2.2)) (1+(1+(1+p^2+((p+1)*p+p^2)))) := by
    obtain ⟨a,b,c⟩ := v
    apply belowCost
    · apply ((oneCost (tip c)).both (U.map (fun x => ord x (a+b*x+c*f x)))).weaken le_rfl
      simpa [graph] using (fun u (h : u ∈ graph f a b c) => h)
    apply ((hb.map (fun B => wall B ∩ graph f a b c)).both
      (U.map (fun x => joinLine (Plane f) (tip c) (ord x (a+b*x+c*f x))))).weaken le_rfl
    rintro L ⟨l,s⟩
    simpa using graph_lines f l s
  have cs (v : K × K) (_ : True) :
      Cost (Below f (stack v.1 v.2)) (1+(1+(1+p^2+(1+p^2)*(1+p^2)))) := by
    apply smallBelow
    apply ((oneCost (tip v.2)).both (U.map (ord v.1))).weaken le_rfl
    simpa [stack] using (fun u (h : u ∈ stack v.1 v.2) => h)
  have ct (x y z : Pt K) : Cost (Below f {x,y,z}) 14 := by
    apply smallBelow (m := 3)
    exact ((oneCost x).both ((oneCost y).both (oneCost z))).weaken le_rfl (by simp)
  have ct₂ (v : (K × K) × (K × K)) (_ : True) :=
    ct (ord v.1.1 v.1.2) (tip v.2.1) (tip v.2.2)
  have ct₃ (v : K × K × K) (_ : True) := ct (tip v.1) (tip v.2.1) (tip v.2.2)
  have T := allCost ((K × K) × (K × K))
  simp only [Fintype.card_prod,hk] at T
  apply ((aux hb cw).both ((aux (g := fun w : K × K × K => graph f w.1 w.2.1 w.2.2) W cg).both
    ((aux (g := fun w : K × K => stack w.1 w.2) V cs).both ((aux (g := fun v : (K × K) × (K × K) => {ord v.1.1 v.1.2,tip v.2.1,tip v.2.2}) T ct₂).both (aux (g := fun v : K × K × K => {tip v.1,tip v.2.1,tip v.2.2}) W ct₃))))).weaken
  · obtain ⟨d,rfl⟩ : ∃ d, p = d+1 := ⟨p-1,by omega⟩
    ring_nf
    omega
  rintro ⟨L,H⟩ ⟨m,l⟩
  change Plane f H at m
  change Below f H L at l
  cases m with
  | wallP x z d => exact .inl ⟨_,⟨x,z,d,rfl⟩,L,l,rfl⟩
  | graphP a b c => exact .inr (.inl ⟨(a,b,c),trivial,L,l,rfl⟩)
  | stackP x c => exact .inr (.inr (.inl ⟨(x,c),trivial,L,l,rfl⟩))
  | two x y c d _ => exact .inr (.inr (.inr (.inl ⟨((x,y),(c,d)),trivial,L,l,rfl⟩)))
  | three a b c _ _ _ => exact .inr (.inr (.inr (.inr ⟨(a,b,c),trivial,L,l,rfl⟩)))

def Weak {E : Type} (M : Flats E 4) (v : Set E × Set E) :=
  M.flat v.1 ∧ M.flat v.2 ∧ v.1 ⊆ v.2

theorem weakCost [Fintype K] (hp : 1 < p) (hk : Fintype.card K = p^2)
    (hb : Cost (Beam f) ((p+1)*p)) : Cost (Weak (geo f)) (256*p^8) := by

  have h := allCost (Pt K)
  simp only [Pt,Fintype.card_sum,Fintype.card_prod,hk] at h
  have h₂ := allCost (Pt K × Pt K)
  simp only [Pt,Fintype.card_sum,Fintype.card_prod,hk] at h₂
  let R (v : Set (Pt K) × Set (Pt K)) := ∃ i j, Layer (Plane f) v.1 i ∧
    Layer (Plane f) v.2 j ∧ v.1 ⊆ v.2 ∧ j < 4
  have c : Cost R (126*p^8) := by
    let J (v : Pt K × Pt K) := joinLine (Plane f) v.1 v.2
    apply ((incCost f hp hk hb).both ((oneCost ((∅ : Set (Pt K)),(∅ : Set (Pt K)))).both
      ((h.map (fun x => (∅,{x}))).both ((h.map (fun x => ({x},{x}))).both
      ((h₂.map (fun w => (∅,J w))).both ((h₂.map (fun w => ({w.1},J w))).both
        (h₂.map (fun w => (J w,J w))))))))).weaken
    · obtain ⟨d,rfl⟩ : ∃ d, p = d+1 := ⟨p-1,by omega⟩
      ring_nf
      omega
    rintro ⟨L,H⟩ ⟨i,j,a,b,s,t⟩
    change Layer (Plane f) L i at a
    change Layer (Plane f) H j at b
    change L ⊆ H at s
    have d := layer_grade (design f) a b s
    cases b with
    | top => omega
    | pl m =>
      left
      refine ⟨m,?_⟩
      rcases d with d | ⟨_,rfl⟩
      · cases a with
        | bot => exact .inl rfl
        | pt x => exact .inr (.inr (.inl ⟨x,s rfl,rfl⟩))
        | ln x y h => exact .inr (.inr (.inr ⟨⟨x,y,h,rfl⟩,s⟩))
        | _ => omega
      exact .inr (.inl rfl)
    | bot =>
      right; left
      rw [Subset.antisymm s (empty_subset _)]
    | pt x =>
      right; right
      rcases d with d | ⟨_,rfl⟩
      · cases a <;> try omega
        exact .inl ⟨x,trivial,rfl⟩
      exact .inr (.inl ⟨x,trivial,rfl⟩)
    | ln x y g =>
      right; right; right; right
      rcases d with d | ⟨_,rfl⟩
      · cases a with
        | bot => exact .inl ⟨(x,y),trivial,rfl⟩
        | pt z =>
          have l := singleton_subset_iff.mp s
          obtain ⟨w,m,i⟩ : ∃ w ∈ joinLine (Plane f) x y, z ≠ w := by
            by_cases e : z = x
            · subst z; exact ⟨y,jr (Plane f) x y,g⟩
            exact ⟨x,jl (Plane f) x y,e⟩
          have e := Subset.antisymm (line_rev (design f) g i l m)
            (show joinLine (Plane f) z w ⊆ joinLine (Plane f) x y from
              fun _ r _ p u v => r _ p (l _ p u v) (m _ p u v))
          exact .inr (.inl ⟨(z,w),trivial,Prod.ext rfl e⟩)
        | _ => omega
      exact .inr (.inr ⟨(x,y),trivial,rfl⟩)
  apply (c.both ((c.map (fun v => (v.2,univ))).both (oneCost (univ,univ)))).weaken
  · have h8 : 1 ≤ p^8 := Nat.one_le_pow _ _ (by omega)
    omega
  rintro ⟨A,B⟩ ⟨⟨i,a⟩,⟨j,b⟩,s⟩
  have t := (geo f).bound a
  change Layer (Plane f) A i at a
  change Layer (Plane f) B j at b
  by_cases e : j < 4
  · exact .inl ⟨i,j,a,b,s,e⟩
  right
  have eB : B = univ := by cases b <;> first | rfl | omega
  subst B
  by_cases g : i < 4
  · exact .inl ⟨(A,A),⟨i,i,a,a,Subset.rfl,g⟩,rfl⟩
  right
  have eA : A = univ := by cases a <;> first | rfl | omega
  subst A; rfl

end
end BinderVecchiRefinedHodgeRoots.Example
