import Conjectures.BinderVecchiRefinedHodgeRoots.Counts
import Conjectures.BinderVecchiRefinedHodgeRoots.Compress
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E I W : Type} [Fintype E] [Fintype I] [Fintype W]
    (M : Flats E 4)

abbrev Label (M : Flats E 4) := {v // Weak M v}

def pack (A B : Set E) := rect A B 0
theorem pack_sub {A B C D : Set E} :
    pack A B ⊆ pack C D ↔ A ⊆ C ∧ B ⊆ D := by
  simpa [pack] using (sub_rect (A := A) (B := B) (C := C) (D := D)
    (by decide : 0 ≤ 1) (by decide : 0 ≤ 1))
theorem unpack {A B C D : Set E} (h : pack A B = pack C D) : A = C ∧ B = D :=
  ⟨Subset.antisymm (pack_sub.mp h.subset).1 (pack_sub.mp h.symm.subset).1,
   Subset.antisymm (pack_sub.mp h.subset).2 (pack_sub.mp h.symm.subset).2⟩

theorem regular {H : Set (Option (D E))} {i} (m : (double M).has H i)
    (h : 0 < i) (k : i < 7) : (double M).flat H ∧ H ≠ ∅ ∧ H ≠ univ :=
  ⟨⟨_,m⟩,fun e => by
    have := (double M).grade m (double M).bot e.subset; omega,
    fun e => by have := (double M).grade (double M).top m e.symm.subset; omega⟩

theorem box {A B : Set E} {i} (a : M.has A i) (b : M.has B i) (h : i+i < 7) :
    (double M).has (pack A B) (i+i) :=
  Tr.box a b (by decide : 0 ≤ 1) h

theorem b₂ {p : ℕ} (size : Cost (Weak M) (256*p^8)) :
    betti (double M) 2 ≤ 4*(256*p^8)^2 * Fintype.card (D E) := by
  let L := Label M
  let g : L × L × Bool × Bool → MS (D E) := fun w =>
    {rect w.1.val.1 w.2.1.val.1 w.2.2.1.toNat, rect w.1.val.2 w.2.1.val.2 w.2.2.2.toNat}
  have cover (m : RingMon M 2) : ∃ w, g w = m.val := by
    have t {A B} (e : m.val = ({A,B} : MS (D E))) (s : A ⊆ B) : ∃ w, g w = m.val := by
      have ok := m.property.2
      rw [e] at ok
      obtain ⟨⟨i,a⟩,_,u⟩ := ok.1 A (by simp)
      obtain ⟨⟨j,b⟩,_,v⟩ := ok.1 B (by simp)
      change Tr M A i at a
      change Tr M B j at b
      cases a with
      | top => contradiction
      | @box X Y _ _ r h k l _ =>
        cases b with
        | top => contradiction
        | @box Z T _ _ t x y z _ =>
          obtain ⟨m,n,_⟩ := (sub_rect l z).mp s
          obtain ⟨d,rfl⟩ : ∃ d : Bool, d.toNat = r := by
            rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
            · exact ⟨false,rfl⟩
            exact ⟨true,rfl⟩
          obtain ⟨f,rfl⟩ : ∃ f : Bool, f.toNat = t := by
            rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
            · exact ⟨false,rfl⟩
            exact ⟨true,rfl⟩
          exact ⟨(⟨(X,Z),⟨_,h⟩,⟨_,x⟩,m⟩,⟨(Y,T),⟨_,k⟩,⟨_,y⟩,n⟩,d,f),e.symm⟩
    obtain ⟨A,B,e⟩ := Multiset.card_eq_two.mp m.property.1
    rcases m.property.2.2 A (by simp [e]) B (by simp [e]) with l | l
    · exact t e l
    exact t (e.trans (Multiset.cons_swap ..)) l
  choose code hc using cover
  have inj : Injective code := fun a b e =>
    Subtype.ext ((hc a).symm.trans ((congrArg g e).trans (hc b)))
  have b := Fintype.card_le_of_injective code inj
  have l : Fintype.card L ≤ 256*p^8 := size.card
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at b
  unfold betti
  apply (Nat.sub_le ..).trans
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_right
  exact b.trans (by rw [show 4*(256*p^8)^2 = 256*p^8*(256*p^8*(2*2)) by ring]; gcongr)

theorem by_table {d n : ℕ} {R J : Type} [Fintype R] [Fintype J]
    (g : R → RingMon M d × D E) (inj : Injective g)
    (kill : ∀ a i, Q (double M) d a (g i) = 0)
    (key : R → Fin n → J) (T : J → Column M d → ℚ)
    (e : ∀ i u, P (double M) d (g i) u = ∑ j, T (key i j) u) :
    Fintype.card R ≤ betti (double M) d + Fintype.card J := by
  let L : Matrix R J ℚ := Matrix.of (fun i a => ∑ j, if key i j = a then 1 else 0)
  apply compress _ _ (complex (double M) d) g inj kill L (Matrix.of T)
  intro i u
  rw [e,Matrix.mul_apply]
  simp only [L,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

structure Tops (I W : Type) where
  c : I → Set E
  top : ∀ i, M.has (c i) 3
  w : I → W → E
  inj : ∀ i, Injective (w i)
  out : ∀ i x, w i x ∉ c i

theorem b₁ (t : Tops M I W) (u : Injective t.c) :
    Fintype.card I ^ 2 * Fintype.card W ≤ betti (double M) 1 +
      2 * Fintype.card I * Fintype.card (D E) := by
  let R := I × I × W
  let G (i j : I) := pack (t.c i) (t.c j)
  have k (i j) : (double M).has (G i j) 6 := box M (t.top i) (t.top j) (by decide)
  let m (i j) : RingMon M 1 := ⟨{G i j},by simp, by
    have h := regular M (k i j) (by decide) (by decide)
    simp [OK,h.1,h.2.1,h.2.2]⟩
  let x (r : R) : D E := .inl (t.w r.1 r.2.2)
  let g (r : R) := (m r.1 r.2.1,x r)
  have inj : Injective g := by
    rintro ⟨i,j,a⟩ ⟨l,r,b⟩ e
    have f : ({G i j} : MS (D E)) = {G l r} := congrArg (fun z : RingMon M 1 × D E => z.1.val) e
    obtain ⟨h,k⟩ := unpack (show G i j = G l r by simpa using f)
    obtain rfl := u h
    obtain rfl := u k
    have eq : t.w i a = t.w i b := Sum.inl.inj (congrArg Prod.snd e)
    rw [t.inj i eq]
  have kill : ∀ a r, Q (double M) 1 a (g r) = 0 := by
    rintro a ⟨i,j,b⟩
    exact killed M (m := m i j) (by simp [m]) (k i j) (Nat.zero_ne_one)
      (.inl (t.w i b)) (t.out i b) a
  let key (r : R) : Fin 2 → Bool × I × D E :=
    ![(true,r.1,x r),(false,r.2.1,x r)]
  let T (v : Bool × I × D E) (s : Column M 1) :=
    side M (d := 1) (t.c v.2.1) 0 v.1 v.2.2 s
  have z := by_table M g inj kill key T (by
    rintro ⟨i,j,a⟩ s
    rw [Fin.sum_univ_two]
    dsimp only [P,Matrix.of_apply,g,m,key,T]
    have look : T (key (i,j,a) 0) s + T (key (i,j,a) 1) s =
        side M (d := 1) (t.c i) 0 true (x (i,j,a)) s +
        side M (d := 1) (t.c j) 0 false (x (i,j,a)) s := rfl
    dsimp only [T,key] at look
    rw [look]
    rw [entry_one,entry_one,← terms M (d := 1)]
    simp only [term,G,pack]; split_ifs <;> simp)
  simpa [R,Fintype.card_prod,pow_two,mul_assoc] using z

structure Long (I W : Type) extends Tops M I W where
  a : I → Set E
  b : I → Set E
  pt : ∀ i, M.has (a i) 1
  ln : ∀ i, M.has (b i) 2
  ab : ∀ i, a i ⊆ b i
  bc : ∀ i, b i ⊆ c i
  sep : ∀ i j, a i = a j → b i = b j → c i = c j → i = j

theorem triple_inj {A B C X Y Z : Set (Option (D E))}
    (a : (double M).has A 2) (b : (double M).has B 4) (c : (double M).has C 6)
    (x : (double M).has X 2) (y : (double M).has Y 4) (z : (double M).has Z 6)
    (h : ({A,B,C} : MS (D E)) = {X,Y,Z}) : A = X ∧ B = Y ∧ C = Z := by
  have no {F G : Set (Option (D E))} {i j} (u : (double M).has F i)
      (v : (double M).has G j) (n : i < j) : F ≠ G := by
    intro e
    have := (double M).grade v u e.symm.subset
    omega
  have k : A ∈ ({X,Y,Z} : MS (D E)) := by rw [← h]; simp
  have e : A = X := by simpa [no a y (by decide), no a z (by decide)] using k
  subst X
  have l : B ∈ ({A,Y,Z} : MS (D E)) := by rw [← h]; simp
  have d : B = Y := by simpa [(no a b (by decide)).symm,no b z (by decide)] using l
  subst Y
  exact ⟨rfl,rfl,by simpa using h⟩

def omitPair (x y : Label M) : MS (D E) :=
  {pack x.val.1 y.val.1,pack x.val.2 y.val.2}

private theorem distribute (p q r s t : Prop)
    (p₁ : Decidable p) (q₁ : Decidable q) (r₁ : Decidable r) (s₁ : Decidable s) (t₁ : Decidable t)
    (P : Decidable p) (Q : Decidable q) (R : Decidable r)
    (S : Decidable s) (T : Decidable t)
    (a b c d e f : ℚ) :
    (@ite ℚ p p₁ ((@ite ℚ r r₁ a 0)+(@ite ℚ s s₁ b 0)+(@ite ℚ t t₁ c 0)) 0) -
    (@ite ℚ q q₁ ((@ite ℚ r r₁ d 0)+(@ite ℚ s s₁ e 0)+(@ite ℚ t t₁ f 0)) 0) =
    (@ite ℚ r R ((@ite ℚ p P a 0) - (@ite ℚ q Q d 0)) 0) +
    (@ite ℚ s S ((@ite ℚ p P b 0) - (@ite ℚ q Q e 0)) 0) +
    (@ite ℚ t T ((@ite ℚ p P c 0) - (@ite ℚ q Q f 0)) 0) := by
  have hp := Subsingleton.elim P p₁
  have hq := Subsingleton.elim Q q₁
  have hr := Subsingleton.elim R r₁
  have hs := Subsingleton.elim S s₁
  have ht := Subsingleton.elim T t₁
  rw [hp,hq,hr,hs,ht]
  by_cases h : p <;> by_cases k : q <;> by_cases l : r <;> by_cases m : s <;>
    by_cases n : t <;> simp [h,k,l,m,n] <;> ring

theorem b₃ (t : Long M I W) :
    Fintype.card I ^ 2 * Fintype.card W ≤ betti (double M) 3 +
      6 * Fintype.card I * Fintype.card (Label M) * Fintype.card (D E) := by
  let R := I × I × W
  let A (i j : I) := pack (t.a i) (t.a j)
  let B (i j : I) := pack (t.b i) (t.b j)
  let C (i j : I) := pack (t.c i) (t.c j)
  have a (i j) : (double M).has (A i j) 2 := box M (t.pt i) (t.pt j) (by decide)
  have b (i j) : (double M).has (B i j) 4 := box M (t.ln i) (t.ln j) (by decide)
  have c (i j) : (double M).has (C i j) 6 := box M (t.top i) (t.top j) (by decide)
  have good (i j) : OK (double M) {A i j,B i j,C i j} := by
    have e := regular M (a i j) (by decide) (by decide)
    have f := regular M (b i j) (by decide) (by decide)
    have h := regular M (c i j) (by decide) (by decide)
    have ab : A i j ⊆ B i j := pack_sub.mpr ⟨t.ab _,t.ab _⟩
    have bc : B i j ⊆ C i j := pack_sub.mpr ⟨t.bc _,t.bc _⟩
    simp [OK,e.1,e.2.1,e.2.2,f.1,f.2.1,f.2.2,h.1,h.2.1,h.2.2,ab,bc,ab.trans bc]
  let m (i j) : RingMon M 3 := ⟨{A i j,B i j,C i j},by simp,good i j⟩
  let x (r : R) : D E := .inl (t.w r.1 r.2.2)
  let g (r : R) := (m r.1 r.2.1,x r)
  have inj : Injective g := by
    rintro ⟨i,j,u⟩ ⟨l,r,v⟩ e
    obtain ⟨s,h,k⟩ := triple_inj M (a i j) (b i j) (c i j) (a l r) (b l r) (c l r)
      (congrArg (fun z : RingMon M 3 × D E => z.1.val) e)
    have ei := t.sep i l (unpack s).1 (unpack h).1 (unpack k).1
    have ej := t.sep j r (unpack s).2 (unpack h).2 (unpack k).2
    subst l r
    have eq : t.w i u = t.w i v := Sum.inl.inj (congrArg Prod.snd e)
    rw [t.inj i eq]
  have kill : ∀ a r, Q (double M) 3 a (g r) = 0 := by
    rintro q ⟨i,j,u⟩
    exact killed M (m := m i j) (by simp [m]) (c i j) Nat.zero_ne_one
      (.inl (t.w i u)) (t.out i u) q
  let del (i : I) : Fin 3 → Label M :=
    ![⟨(t.b i,t.c i),⟨2,t.ln i⟩,⟨3,t.top i⟩,t.bc i⟩,
      ⟨(t.a i,t.c i),⟨1,t.pt i⟩,⟨3,t.top i⟩,(t.ab i).trans (t.bc i)⟩,
      ⟨(t.a i,t.b i),⟨1,t.pt i⟩,⟨2,t.ln i⟩,t.ab i⟩]
  let val (i : I) := ![t.a i,t.b i,t.c i]
  let J := Bool × Fin 3 × I × Label M × D E
  let key (r : R) : Fin 6 → J :=
    ![(true,0,r.1,del r.2.1 0,x r),(false,0,r.2.1,del r.1 0,x r),
      (true,1,r.1,del r.2.1 1,x r),(false,1,r.2.1,del r.1 1,x r),
      (true,2,r.1,del r.2.1 2,x r),(false,2,r.2.1,del r.1 2,x r)]
  let T (v : J) (s : Column M 3) : ℚ :=
    let j := v.2.1
    let i := v.2.2.1
    let q := v.2.2.2.1
    side M (d := 3) (val i j)
      (if v.1 then omitPair M (del i j) q else omitPair M q (del i j)) v.1 v.2.2.2.2 s
  have z := by_table M g inj kill key T (by
    rintro ⟨i,j,w⟩ s
    let y := x (i,j,w)
    let e := s.1.val
    have no {F G : Set (Option (D E))} {u v} (h : (double M).has F u)
        (k : (double M).has G v) (n : u < v) : F ≠ G := by
      intro eq; have := (double M).grade k h eq.symm.subset; omega
    have expand := entry_three (no (a i j) (b i j) (by decide))
      (no (a i j) (c i j) (by decide)) (no (b i j) (c i j) (by decide)) e
    let part (p q : Set E) (m : MS (D E)) :=
      side M (d := 3) p m true y s + side M (d := 3) q m false y s
    have regroup (a b c d e f : ℚ) : a+(b+(c+(d+(e+f)))) = (a+b+(c+d))+(e+f) := by ring
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    rw [regroup]
    have look : T (key (i,j,w) 0) s + T (key (i,j,w) 1) s +
        (T (key (i,j,w) 2) s + T (key (i,j,w) 3) s) +
        (T (key (i,j,w) 4) s + T (key (i,j,w) 5) s) =
        (part (t.a i) (t.a j) {B i j,C i j} +
         part (t.b i) (t.b j) {A i j,C i j}) + part (t.c i) (t.c j) {A i j,B i j} := rfl
    refine Eq.trans ?_ look.symm
    dsimp only [P,Matrix.of_apply,g,m]
    unfold part
    rw [← terms M (d := 3),← terms M (d := 3),← terms M (d := 3),expand,expand]
    simp only [term,A,B,C,pack,e,y]
    apply distribute)
  simp only [R,J,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at z
  convert z using 1 <;> ring

end
end BinderVecchiRefinedHodgeRoots.Example
