import Conjectures.KashimaOzekiKtreeOddColoringPins

/-! Reduction by slot symmetries. The same relabeling acts on the slots and
on their colors, but not on the two spare colors. -/
namespace KashimaOzekiKtreeOddColoring.Check

open Equiv
variable {k : ℕ} {S T U V : Words} {D : Menu}

abbrev Sym (k : ℕ) := Equiv.Perm (Fin k)
def recolor (p : Sym k) (v : Col k) : Col k :=
  if h : v.val < k then slot (p ⟨v,h⟩) else v

@[simp] theorem recolor_slot (p : Sym k) (i : Fin k) : recolor p (slot i) = slot (p i) := by
  simp [recolor,slot]
@[simp] theorem recolor_hub (p : Sym k) : recolor p (hub k) = hub k := by
  simp [recolor,hub]
@[simp] theorem recolor_spare (p : Sym k) : recolor p (spare k) = spare k := by
  simp [recolor,spare]
theorem cases_col (v : Col k) : (∃ i : Fin k, v = slot i) ∨ v = hub k ∨ v = spare k := by
  by_cases h : v.val < k
  · exact Or.inl ⟨⟨v,h⟩,rfl⟩
  right; simp [hub,spare,Fin.ext_iff]; omega

def paint (p : Sym k) : Pal k where
  toFun := recolor p
  invFun := recolor p.symm
  left_inv := by
    intro x; rcases cases_col x with ⟨i,rfl⟩|rfl|rfl <;> simp
  right_inv := by
    intro x; rcases cases_col x with ⟨i,rfl⟩|rfl|rfl <;> simp

def act (p : Sym k) := liftPal (paint p)
variable {p q : Sym k}
theorem act_apply (p : Sym k) (r : Mask k) (c : Col k) : act p r c = r (recolor p.symm c) := rfl
@[simp] theorem act_trans (p q : Sym k) (r : Mask k) :
    act (p.trans q) r = act q (act p r) := by
  funext c; rcases cases_col c with ⟨i,rfl⟩|rfl|rfl <;> simp [act_apply]
@[simp] theorem act_id (r : Mask k) : act (Equiv.refl _) r = r := by
  funext c; rcases cases_col c with ⟨i,rfl⟩|rfl|rfl <;> simp [act_apply]
@[simp] theorem act_inv (p : Sym k) (r : Mask k) : act p.symm (act p r) = r := by
  rw [← act_trans]; simp

/-- Every source word has a target word; this suffices to transport avoidance
from the source to the target. -/
def Rot (p : Sym k) (S T : Words) : Prop :=
  ∀ x ∈ S, ∃ y ∈ T, ∀ i : Fin k, sig y (p i) = act p (sig x i)
def Same (p : Sym k) (S T : Words) := Rot p S T ∧ Rot p.symm T S

theorem Rot.id : Rot (Equiv.refl (Fin k)) S S :=
  fun x hx => ⟨x,hx,by simp⟩
theorem Same.id : Same (Equiv.refl (Fin k)) S S := ⟨Rot.id,Rot.id⟩
theorem Same.rev (h : Same p S T) : Same p.symm T S := ⟨h.2,h.1⟩

theorem Rot.trans (h : Rot p S T) (g : Rot q T U) : Rot (p.trans q) S U := by
  intro x hx
  obtain ⟨t,ht,he⟩ := h x hx
  obtain ⟨u,hu,hf⟩ := g t ht
  exact ⟨u,hu,fun i => by simp [hf,he]⟩

theorem Same.trans (h : Same p S T) (g : Same q T U) : Same (p.trans q) S U :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem Rot.prod (h : Rot p S T) (g : Rot p U V) :
    Rot p (Check.prod S U) (Check.prod T V) := by
  intro x hx
  obtain ⟨s,hs,u,hu,rfl⟩ := mem_prod.mp hx
  obtain ⟨t,ht,he⟩ := h s hs
  obtain ⟨v,hv,hf⟩ := g u hu
  refine ⟨_,mem_prod.mpr ⟨_,ht,_,hv,rfl⟩,fun i => ?_⟩
  unfold sig at *
  rw [read_xor,read_xor,he,hf,map_add]

def Stable (k : ℕ) (D : Menu) :=
  ∀ (p : Sym k) (X : Words), X ∈ D → ∃ Y ∈ D, Same p X Y

theorem Fits.rot (h : Fits k D S) (st : Stable k D) (p : Sym k) (r : Rot p S T) :
    Fits k D T := by
  obtain ⟨X,hX,hx⟩ := h
  obtain ⟨Y,hY,ty⟩ := st p X hX
  refine ⟨Y,hY,?_⟩
  rintro b ⟨_,⟨y,hy,rfl⟩,hb⟩
  obtain ⟨x,xt,xe⟩ := ty.2 y hy
  obtain ⟨u,hu,he⟩ := hx (fun i => act p.symm (b (p i))) ⟨_,⟨x,xt,rfl⟩,by
    intro i
    have H := (map_ne_zero_iff (act p.symm) (act p.symm).injective).mpr (hb (p i))
    have := xe (p i)
    rw [Equiv.symm_apply_apply] at this
    rw [map_add, ← this] at H
    exact H⟩
  obtain ⟨v,hv,hve⟩ := r u hu
  refine ⟨_,hv,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := p.surjective j
  rw [hve]
  apply (map_ne_zero_iff (act p.symm) (act p.symm).injective).mp
  rw [map_add, act_inv]
  exact he i

def InBag (p : Sym k) (S T : Words) :=
  ∀ x ∈ S, ∃ y ∈ T, read y k = act p (read x k) ∧
    ∀ i : Fin k, sig y (p i) = act p (sig x i)

theorem InBag.prod (h : InBag p S T) (g : InBag p U V) :
    InBag p (Check.prod S U) (Check.prod T V) := by
  intro x hx
  obtain ⟨s,hs,u,hu,rfl⟩ := mem_prod.mp hx
  obtain ⟨t,ht,hc,he⟩ := h s hs
  obtain ⟨v,hv,hc',hf⟩ := g u hu
  refine ⟨_,mem_prod.mpr ⟨_,ht,_,hv,rfl⟩,?_,fun i => ?_⟩
  · rw [read_xor,read_xor,hc,hc',map_add]
  unfold sig at *
  rw [read_xor,read_xor,he,hf,map_add]

theorem act_swap (p : Sym k) (r : Mask k) (a b : Col k) :
    pushMask (Equiv.swap (recolor p a) (recolor p b)) (act p r) =
    act p (pushMask (Equiv.swap a b) r) := by
  funext c
  simp only [pushMask, act_apply, Equiv.symm_swap]
  congr 1
  change (paint p).symm (Equiv.swap (paint p a) (paint p b) c) =
    Equiv.swap a b ((paint p).symm c)
  let e := paint p
  change e.symm (Equiv.swap (e a) (e b) c) = Equiv.swap a b (e.symm c)
  by_cases ha : c = e a
  · subst c; simp
  by_cases hb : c = e b
  · subst c; simp
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne
    (by simpa [Equiv.symm_apply_eq] using ha) (by simpa [Equiv.symm_apply_eq] using hb)]

theorem Rot.band (hk : k ≤ 5) (h : Rot p S T) (i : Fin k) :
    InBag p (Check.band k i S) (Check.band k (p i) T) := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,hu,hu'⟩ := h _ hs
  refine ⟨_,List.mem_map.mpr ⟨_,hu,rfl⟩,?_,fun j => ?_⟩
  · rw [(lift_read hk _ _).1,(lift_read hk _ _).1,hu']
    simpa using act_swap p (sig s i) (slot i) (hub k)
  change read _ (p j) = act p (read _ j)
  rw [(lift_read hk _ _).2,(lift_read hk _ _).2,hu']
  by_cases e : j = i
  · simp [e]
  simpa [e] using act_swap p (sig s j) (slot i) (hub k)


theorem act_dot (p : Sym k) (c : Col k) : act p (dot c) = dot (recolor p c) := lift_dot (paint p) c

theorem act_roots (p : Sym k) : act p roots = roots := by
  simp only [roots,map_sum,act_dot,recolor_slot]
  exact Equiv.sum_comp p (fun i => dot (slot i))

theorem InBag.branch (hk : k ≤ 5) (g : InBag p S T) :
    Rot p (Check.branch k S) (Check.branch k T) := by
  intro u hu
  obtain ⟨x,hx,hxu⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hy,hyc,hy'⟩ := g x hx
  obtain ⟨cx,_⟩ := finish_ok hk hxu
  have cy := (map_ne_zero_iff (act p) (act p).injective).mpr cx
  rw [map_add,act_roots,← hyc] at cy
  have ly : lane k y k ≠ 2^k-1 := by
    intro he
    have eq : read (k := k) (lane k y k) 0 = read y k := by
      funext c; simp [lane,read,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    rw [he, full_read hk] at eq
    exact (no_pair _ _).mp cy eq.symm
  have H (i : Fin k) : read (y ^^^ stamps k) (p i) = act p (read (x ^^^ stamps k) i) := by
    unfold sig at hy'
    rw [read_xor,read_xor,hy',map_add,stamp_read hk,stamp_read hk,act_dot,recolor_hub]
  unfold finish at hxu
  split at hxu
  · simp at hxu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hxu
  rcases hxu with rfl | rfl
  · exact ⟨_,List.mem_flatMap.mpr ⟨y,hy,by simp [finish,ly]⟩,H⟩
  refine ⟨flip k (k+1) (y ^^^ stamps k),List.mem_flatMap.mpr ⟨y,hy,by simp [finish,ly]⟩,fun i => ?_⟩
  unfold sig
  erw [flip_read hk _ (hub k) (spare k) (p i).isLt.le,
    flip_read hk _ (hub k) (spare k) i.isLt.le]
  rw [H]
  simpa using act_swap p (read (x ^^^ stamps k) i) (hub k) (spare k)

theorem InBag.free (g : InBag p S T) (h : Free k (k+1) S) :
    Free k (k+1) T := by
  intro b
  let f := fun i => act p.symm (b (if h : i < k then p ⟨i,h⟩ else k))
  obtain ⟨x,hx,hb⟩ := h f
  obtain ⟨y,hy,hc,he⟩ := g x hx
  refine ⟨_,hy,fun i hi => ?_⟩
  apply (map_ne_zero_iff (act p.symm) (act p.symm).injective).mp
  rw [map_add]
  by_cases ik : i = k
  · subst i; rw [hc,act_inv]; simpa [f] using hb k (by omega)
  obtain ⟨j,hj⟩ := p.surjective (⟨i,by omega⟩ : Fin k)
  have := he j
  rw [hj] at this
  change read y i = act p (read x j) at this
  rw [this,act_inv]
  simpa [f,hj] using hb j.val (by omega)

def diff (k : ℕ) := (leaf k)[0]! ^^^ (leaf k)[1]!
def Details (k : ℕ) : Prop :=
  (∀ i : Fin k, read (diff k) i = dot (hub k) + dot (spare k)) ∧
  ∀ i : Fin k, delta k i = lift k i (diff k)

theorem delta_rot (h : Details k) (p : Sym k) : Rot p [0,diff k] [0,diff k] := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨0,by simp,by simp [sig,read_zero]⟩
  rw [List.mem_singleton.mp hx]
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),
    fun i => by simp [sig,h.1,act_dot]⟩

theorem delta_move (hk : k ≤ 5) (h : Details k) (p : Sym k) (i : Fin k) :
    InBag p [0,delta k i] [0,delta k (p i)] := by
  simpa [band,lift_zero,← h.2] using Rot.band hk (delta_rot h p) i

theorem Rot.fans (hk : k ≤ 5) (h : Details k) (r : Rot p S T) (g : TestsThree k S) :
    TestsThree k T := by
  have H (i j l : Fin k) (a : i ≠ j) (b : i ≠ l) (c : j ≠ l) :=
    ((r.band hk i).prod ((delta_move hk h p j).prod (delta_move hk h p l))).free
      (g _ _ _ i.isLt j.isLt l.isLt (fun e => a (Fin.ext e)) (fun e => b (Fin.ext e))
        (fun e => c (Fin.ext e)))
  intro i j l hi hj hl ij il jl
  let x : Fin k := ⟨i,hi⟩
  let y : Fin k := ⟨j,hj⟩
  let z : Fin k := ⟨l,hl⟩
  have a : x ≠ y := fun e => ij (congrArg Fin.val e)
  have b : x ≠ z := fun e => il (congrArg Fin.val e)
  have c : y ≠ z := fun e => jl (congrArg Fin.val e)
  simpa [x,y,z] using H (p.symm x) (p.symm y) (p.symm z)
    (p.symm.injective.ne a) (p.symm.injective.ne b) (p.symm.injective.ne c)

theorem Rot.free (g : Rot p S T) (h : Free k k S) : Free k k T := by
  intro b
  obtain ⟨x,hx,hb⟩ := h (fun i => act p.symm (b (if h : i < k then p ⟨i,h⟩ else k)))
  obtain ⟨y,hy,he⟩ := g x hx
  refine ⟨_,hy,fun i hi => ?_⟩
  apply (map_ne_zero_iff (act p.symm) (act p.symm).injective).mp
  obtain ⟨j,hj⟩ := p.surjective (⟨i,hi⟩ : Fin k)
  have := he j
  rw [hj] at this
  change read y i = act p (read x j) at this
  rw [map_add,this,act_inv]
  simpa [hj] using hb j.val j.isLt

theorem Rot.kills (h : Details k) (g : Rot p S T) (f : kills k S) :
    Free k k (Check.prod T [0,diff k]) :=
  (g.prod (delta_rot h p)).free (clear_ok f)


def move (k a b x : ℕ) :=
  let v := lane k x a ^^^ lane k x b
  flip a b ((x ^^^ line v a) ^^^ line v b)

def moved (k a b : ℕ) (X : Words) := X.map (move k a b)

theorem exchange (hk : k ≤ 5) (a b : Fin k) (x : ℕ) (i : Fin k) :
    sig (move k a b x) (Equiv.swap a b i) = act (Equiv.swap a b) (sig x i) := by
  let v := lane k x a ^^^ lane k x b
  have sm : v < 2 ^ 8 := Nat.xor_lt_two_pow (small_lane hk _ _) (small_lane hk _ _)
  have he (j : Fin k) : read (k := k) (lane k x j) 0 = read x j := by
    funext c; simp [lane,read,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  have hv : read (k := k) v 0 = read x a + read x b := by unfold v; rw [read_xor,he,he]
  have ch : act (Equiv.swap a b) (sig x i) =
      pushMask (Equiv.swap (slot a) (slot b)) (sig x i) := by
    funext c
    rw [act_apply, pushMask,Equiv.symm_swap,Equiv.symm_swap]
    congr 1
    rcases cases_col c with ⟨j,rfl⟩|rfl|rfl
    · by_cases ja : j = a
      · subst j; simp
      by_cases jb : j = b
      · subst j; simp
      rw [recolor_slot,Equiv.swap_apply_of_ne_of_ne ja jb,
        Equiv.swap_apply_of_ne_of_ne (by simp [slot,Fin.ext_iff]; exact fun e => ja (Fin.ext e))
          (by simp [slot,Fin.ext_iff]; exact fun e => jb (Fin.ext e))]
    · rw [recolor_hub,Equiv.swap_apply_of_ne_of_ne] <;> simp [hub,slot,Fin.ext_iff] <;> omega
    · rw [recolor_spare,Equiv.swap_apply_of_ne_of_ne] <;> simp [spare,slot,Fin.ext_iff] <;> omega
  rw [ch]
  change read (flip a b ((x ^^^ line v a) ^^^ line v b)) _ = _
  erw [flip_read hk _ (slot a) (slot b) (Equiv.swap a b i).isLt.le]
  congr 1
  have twice (r : Mask k) : r + r = 0 := by
    ext c; simp [← two_mul, show (2 : ZMod 2) = 0 by decide]
  rw [read_xor,read_xor,line_read _ _ hk sm,line_read _ _ hk sm,hv]
  by_cases ab : a = b
  · subst b; simp [twice,sig]
  by_cases ia : i = a
  · subst i; simp [Fin.val_inj,Ne.symm ab,← add_assoc,sig]
    rw [add_comm,← add_assoc,twice,zero_add]
  by_cases ib : i = b
  · subst i; simp [Fin.val_inj,ab,← add_assoc,twice,sig]
  simp [Equiv.swap_apply_of_ne_of_ne ia ib,Fin.val_inj,ia,ib,sig]

theorem move_ok (hk : k ≤ 5) (a b : Fin k) (S : Words) :
    Same (Equiv.swap a b) S (moved k a b S) := by
  constructor
  · exact fun x hx => ⟨_,List.mem_map.mpr ⟨_,hx,rfl⟩,exchange hk a b x⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  refine ⟨x,hx,fun i => ?_⟩
  let p := Equiv.swap a b
  have eq := exchange hk a b x (p.symm i)
  change sig (move k a b x) (p (p.symm i)) = _ at eq
  rw [p.apply_symm_apply] at eq
  rw [eq, act_inv]

def rigid (k m : ℕ) (X : Words) : Bool :=
  (List.range m).all fun j => (List.range m).all fun l => j == l ||
    (moved k j l X).all fun y => X.contains y

def Fixed (m : ℕ) (p : Sym k) := ∀ i : Fin k, m ≤ i.val → p i = i

theorem swap_rigid {m} (hk : k ≤ 5) (h : rigid k m S) (a b : Fin k)
    (ha : a.val < m) (hb : b.val < m) : Same (Equiv.swap a b) S S := by
  by_cases e : a = b
  · subst b; simpa using (Same.id (S := S) (k := k))
  have g := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr ha)) _
    (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true,beq_iff_eq,Fin.val_inj,e,false_or] at g
  have r : Rot (Equiv.swap a b) S S := fun x hx =>
    ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp g _ (List.mem_map.mpr ⟨_,hx,rfl⟩)),
      exchange hk a b x⟩
  exact ⟨r,by simpa using r⟩

theorem peel {n} (hn : n < k) (hp : Fixed (n+1) p) :
    let a : Fin k := ⟨n,hn⟩
    (p a).val ≤ n ∧ Fixed n (p.trans (Equiv.swap a (p a))) := by
  let a : Fin k := ⟨n,hn⟩
  have bd : (p a).val ≤ n := by
    by_contra ht
    have := p.injective (hp (p a) (by omega))
    have := congrArg Fin.val this
    simp [a] at *; omega
  refine ⟨bd,fun i hi => ?_⟩
  change Equiv.swap a (p a) (p i) = i
  by_cases ia : i = a
  · subst i; simp
  have h : i.val ≠ n := fun e => ia (Fin.ext e)
  rw [hp i (by omega),Equiv.swap_apply_of_ne_of_ne ia (fun e => by rw [e] at hi h; omega)]

theorem unpeel {p : Sym k} (a : Fin k) :
    (p.trans (Equiv.swap a (p a))).trans (Equiv.swap a (p a)) = p := by
  ext i; simp

def orbit (k m : ℕ) (X : Words) : ℕ → Menu
  | 0 => [X]
  | n+1 => if n < m then [X] else
    (List.range (n+1)).flatMap fun i => (orbit k m X n).map (moved k n i)

theorem orbit_mem {n m} (hk : k ≤ 5) (hn : n ≤ k) (h : T ∈ orbit k m S n) :
    ∃ p : Sym k, Same p S T := by
  induction n generalizing T with
  | zero =>
    simp [orbit] at h; subst T; exact ⟨_,Same.id⟩
  | succ n ih =>
    rw [orbit] at h
    split at h
    · rw [List.mem_singleton.mp h]; exact ⟨_,Same.id⟩
    obtain ⟨j,hj,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h'
    obtain ⟨q,hq⟩ := ih (by omega) hu
    have := List.mem_range.mp hj
    exact ⟨_,hq.trans (move_ok hk ⟨n,by omega⟩ ⟨j,by omega⟩ U)⟩


theorem rigid_same {m n} (hk : k ≤ 5) (hr : rigid k m S)
    (hn : n ≤ k) (hm : n ≤ m) (hp : Fixed n p) : Same p S S := by
  induction n generalizing p with
  | zero =>
    have : p = Equiv.refl _ := Equiv.ext fun i => hp _ (Nat.zero_le _)
    subst p; exact Same.id
  | succ n ih =>
    let a : Fin k := ⟨n,by omega⟩
    obtain ⟨bd,g⟩ := peel (by omega) hp
    have := (ih (by omega) (by omega) g).trans
      (swap_rigid hk hr a (p a) (by exact Nat.lt_of_succ_le hm) (by exact lt_of_le_of_lt bd hm))
    rwa [unpeel] at this

theorem orbit_all {n m} (hk : k ≤ 5) (hr : rigid k m S) (hn : n ≤ k) (hp : Fixed n p) :
    ∃ T ∈ orbit k m S n, Same p S T := by
  induction n generalizing p with
  | zero => exact ⟨S,by simp [orbit],rigid_same hk hr hn (by omega) hp⟩
  | succ n ih =>
    rw [orbit]
    split
    · exact ⟨S,by simp,rigid_same hk hr hn (by omega) hp⟩
    let a : Fin k := ⟨n,by omega⟩
    obtain ⟨bd,g⟩ := peel (by omega) hp
    obtain ⟨T,ht,t⟩ := ih (by omega) g
    refine ⟨_,List.mem_flatMap.mpr ⟨(p a).val,List.mem_range.mpr (Nat.lt_succ_of_le bd),
      List.mem_map.mpr ⟨_,ht,rfl⟩⟩,?_⟩
    have := t.trans (move_ok hk a (p a) T)
    rwa [unpeel] at this

abbrev Seed := ℕ × Words
abbrev Seeds := List Seed
def expand (k : ℕ) (X : Seeds) : Menu := X.flatMap fun r => orbit k r.1 r.2 k
def symmetric (k : ℕ) (X : Seeds) := X.all fun r => rigid k r.1 r.2

theorem expand_mem {X : Seeds} (hk : k ≤ 5) (h : T ∈ expand k X) :
    ∃ r ∈ X, ∃ p : Sym k, Same p r.2 T := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  exact ⟨_,hr,orbit_mem hk le_rfl h⟩

theorem expand_all {X : Seeds} (hk : k ≤ 5) (hs : symmetric k X) {r} (h : r ∈ X)
    (p : Sym k) : ∃ T ∈ expand k X, Same p r.2 T := by
  obtain ⟨T,ht,g⟩ := orbit_all hk (List.all_eq_true.mp hs r h) le_rfl
    (p := p) (by intro i hi; omega)
  exact ⟨T,List.mem_flatMap.mpr ⟨r,h,ht⟩,g⟩

theorem stable_all {X : Seeds} (hk : k ≤ 5) (hs : symmetric k X) : Stable k (expand k X) := by
  intro p S h
  obtain ⟨r,hr,q,g⟩ := expand_mem hk h
  obtain ⟨T,ht,w⟩ := expand_all hk hs hr (q.trans p)
  refine ⟨T,ht,?_⟩
  have hh : q.symm.trans (q.trans p) = p := by ext; simp
  simpa only [hh] using g.rev.trans w

theorem Stable.zero (h : Stable k D) : Stable k ([0] :: D) := by
  intro p X hx
  rcases List.mem_cons.mp hx with rfl|hx
  · have hh (q : Sym k) : Rot q [0] [0] := by
      intro x hx; rw [List.mem_singleton.mp hx]; exact ⟨0,by simp,by simp [sig,read_zero]⟩
    exact ⟨_,List.mem_cons_self,hh _,hh _⟩
  obtain ⟨Y,hy,h'⟩ := h p X hx
  exact ⟨_,List.mem_cons_of_mem _ hy,h'⟩

theorem merge_seed {X : Seeds} {Y : Menu} (hk : k ≤ 5)
    (ds : Stable k D) (ys : Stable k Y)
    (h : Merges k D (X.map Prod.snd) Y) : Merges k D (expand k X) Y := by
  intro s hs t ht
  obtain ⟨r,hr,p,g⟩ := expand_mem hk hs
  obtain ⟨v,hv,gv⟩ := ys p.symm t ht
  exact (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩) _ hv).rot ds p (g.1.prod gv.2)

theorem one_seed {X : Seeds} (hk : k ≤ 5)
    (ds : Stable k D) (h : Satisfies k D (X.map Prod.snd)) :
    Satisfies k D (expand k X) := by
  intro s hs i hi
  obtain ⟨r,hr,p,g⟩ := expand_mem hk hs
  let j := p.symm ⟨i,hi⟩
  have H := (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩) j.val j.isLt).rot ds p
    ((g.1.band hk j).branch hk)
  simpa [j] using H

def AllPairs (k : ℕ) (D X Y : Menu) :=
  ∀ i j : Fin k, i ≠ j → Pairs k i j D X Y

theorem allPairs_seed {X : Seeds} {Y : Menu} (hk : k ≤ 5)
    (ds : Stable k D) (ys : Stable k Y)
    (h : AllPairs k D (X.map Prod.snd) Y) : AllPairs k D (expand k X) Y := by
  intro i j ij s hs t ht
  obtain ⟨r,hr,p,g⟩ := expand_mem hk hs
  obtain ⟨v,hv,gv⟩ := ys p.symm t ht
  have H := (h _ _ (p.symm.injective.ne ij) _ (List.mem_map.mpr ⟨r,hr,rfl⟩) _ hv).rot
    ds p (((g.1.band hk _).prod (gv.2.band hk _)).branch hk)
  simpa using H

end KashimaOzekiKtreeOddColoring.Check

