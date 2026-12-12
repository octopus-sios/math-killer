import Conjectures.UniqueMaximumPlanar.Euler

/-! # Labels of cycles and connected parts -/

namespace UniqueMaximumPlanar.Closure.Rotation
noncomputable section
open Classical Fintype
variable {D A : Type} [Fintype D]

abbrev Labels (p q : D → D) := Set.range (cls p q)

def lab (p q : D → D) (i : D) : Labels p q := ⟨_,i,rfl⟩

lemma asParts (p q : D → D) : Parts p q (lab p q) := by
  constructor
  · rintro ⟨_,i,rfl⟩; exact ⟨i,rfl⟩
  · exact fun i => Subtype.ext (cl p q i)
  · exact fun i => Subtype.ext (cr p q i)
  · exact fun s a b _ _ e => (cls_iff.mp (congrArg Subtype.val e) s a b).mp

lemma asCycles (p : D → D) : Cycles p (lab id p) := by
  have h := asParts id p
  exact ⟨h.onto,h.right,fun s => h.single s (fun _ => Iff.rfl)⟩

lemma parts_num [Fintype A] {l : D → A} {p q : D → D} (h : Parts p q l) :
    parts p q = card A := by
  rw [← num_surj h.onto]
  apply num_eq
  intro i j
  constructor
  · intro he
    exact h.single (fun k => cls p q i = cls p q k) (fun k => by simp only [cl])
      (fun k => by simp only [cr]) i j he rfl
  · intro he
    exact ((cls_iff.mp he) (fun k => l i = l k) (fun k => by simp only [h.left])
      (fun k => by simp only [h.right])).mp rfl

lemma forward {p : D → D} (hinj : Function.Injective p)
    {s : D → Prop} (h : ∀ i, s i → s (p i)) : Inv p s := by
  let f : Subtype s → Subtype s := fun i => ⟨p i,h i i.property⟩
  have inj : Function.Injective f := by
    intro x y he
    have e : p x = p y := congrArg Subtype.val he
    exact Subtype.ext (hinj e)
  have hs : Function.Surjective f := Finite.injective_iff_surjective.mp inj
  intro i
  refine ⟨fun hi => ?_,h i⟩
  obtain ⟨j,hj⟩ := hs ⟨p i,hi⟩
  have : j.val = i := hinj (congrArg Subtype.val hj)
  rw [← this]; exact j.property

lemma reach {p : D → D} {l : D → A} (h : Cycles p l) (hi : Function.Injective p)
    {x y : D} (e : l x = l y) : ∃ k : ℕ, p^[k] x = y := by
  let s z := ∃ k : ℕ, p^[k] x = z
  have f : Inv p s := by
    apply forward hi
    rintro _ ⟨k,rfl⟩
    exact ⟨k+1,Function.iterate_succ_apply' ..⟩
  exact h.single s f x y e ⟨0,rfl⟩

omit [Fintype D] in
lemma apply_it {p : D → D} {l : D → A} (h : ∀ i, l (p i) = l i)
    (x : D) (k : ℕ) : l (p^[k] x) = l x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',h,ih]

lemma count_min {p : D → D} (hi : Function.Injective p)
    {key : D → ℕ} (hk : Function.Injective key) :
    cyc p = card {i // ∀ k : ℕ, key i ≤ key (p^[k] i)} := by
  let l := lab id p
  let good i := ∀ k : ℕ, key i ≤ key (p^[k] i)
  have hc : Cycles p l := asCycles _
  let f (i : Subtype good) := l i
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      obtain ⟨n,hn⟩ := reach hc hi (x := i) (y := j) he
      obtain ⟨m,hm⟩ := reach hc hi (x := j) (y := i) he.symm
      have a := i.property n
      have b := j.property m
      rw [hn] at a; rw [hm] at b
      exact Subtype.ext (hk (le_antisymm a b))
    · intro c
      let S := Finset.univ.filter fun i => l i = c
      have mem (i) : i ∈ S ↔ l i = c := by simp [S]
      obtain ⟨x,hx⟩ := hc.onto c
      obtain ⟨i,hi',hmin⟩ := Finset.exists_min_image S key ⟨x,(mem _).mpr hx⟩
      have e := (mem _).mp hi'
      exact ⟨⟨i,fun k => hmin _ ((mem _).mpr ((apply_it hc.same i k).trans e))⟩,e⟩
  exact card_congr (Equiv.ofBijective f hb).symm

end
end UniqueMaximumPlanar.Closure.Rotation


/-!
# From list rotations to paired darts
-/

namespace UniqueMaximumPlanar.Closure.Rotation
noncomputable section
open Classical Fintype

lemma after_mem (a : ℕ) {l : List ℕ} {x} (hx : x ∈ l) :
    after a x l = a ∨ after a x l ∈ l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [after]
    by_cases e : y = x
    · rw [ite_eq_left e]
      cases l <;> simp
    rw [ite_eq_right e]
    exact (ih ((List.mem_cons.mp hx).resolve_left (Ne.symm e))).imp_right
      (fun h => List.mem_cons.mpr (Or.inr h))

lemma propagate (a : ℕ) (s : ℕ → Prop) {l : List ℕ} (hn : l.Nodup)
    (h : ∀ i ∈ l, s i → s (after a i l)) :
    ((∃ i ∈ l, s i) → s a) ∧ (s (l.headD a) → ∀ i ∈ l, s i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    have hh : s i → s (l.headD a) := by
      simpa only [after,ite_true] using h i (by simp)
    have ht (x) (hx : x ∈ l) : s x → s (after a x l) := by
      have ne : i ≠ x := fun e => hi (e.symm ▸ hx)
      simpa only [after,ite_eq_right ne] using h x (List.mem_cons.mpr (Or.inr hx))
    obtain ⟨hb,hf⟩ := ih hl ht
    constructor
    · rintro ⟨j,hj,hj'⟩
      rcases List.mem_cons.mp hj with rfl|e
      · have := hh hj'
        cases l with
        | nil => exact this
        | cons z zs => exact hb ⟨z,by simp,this⟩
      · exact hb ⟨j,e,hj'⟩
    · intro hi' j hj
      rcases List.mem_cons.mp hj with rfl|e
      · exact hi'
      · exact hf (hh hi') j e

abbrev Flag (n : ℕ) (r : ℕ → List ℕ) :=
  Σ v : Fin n, {w : ℕ // w ∈ (r v).toFinset}

variable {n : ℕ} {r : ℕ → List ℕ} {G : SimpleGraph (Fin n)}

structure Rows (G : SimpleGraph (Fin n)) (r : ℕ → List ℕ) : Prop where
  conn : G.Connected
  many : 1 < n
  orders : ∀ v : Fin n, (r v).Nodup ∧ (∀ w ∈ r v, w < n) ∧
    ∀ w : Fin n, G.Adj v w ↔ w.val ∈ r v

namespace Rows

variable (h : Rows G r)

def raw (i : Flag n r) := (i.1.val,i.2.val)

lemma raw_inj : Function.Injective (raw (n := n) (r := r)) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ he
  have e : v = w := Fin.ext (congrArg Prod.fst he)
  subst w
  have : x = y := Subtype.ext (congrArg Prod.snd he)
  subst y
  rfl

lemma mem (i : Flag n r) : i.2.val ∈ r i.1 := List.mem_toFinset.mp i.2.property

def dest (h : Rows G r) (i : Flag n r) : Fin n :=
  ⟨i.2,(h.orders i.1).2.1 _ (mem i)⟩

lemma adj (i : Flag n r) : G.Adj i.1 (h.dest i) :=
  ((h.orders i.1).2.2 _).mpr (mem i)

def dart (h : Rows G r) {x y : Fin n} (e : G.Adj x y) : Flag n r :=
  ⟨x, y.val, List.mem_toFinset.mpr (((h.orders x).2.2 y).mp e)⟩

def flip (h : Rows G r) (i : Flag n r) := h.dart (h.adj i).symm

lemma rev : Function.Involutive h.flip := fun _ => raw_inj rfl

lemma ne (i : Flag n r) : h.flip i ≠ i := fun e =>
  (h.adj i).ne (congrArg Sigma.fst e.symm)

def rot (i : Flag n r) : Flag n r :=
  let l := r i.1
  let a := l.headD i.2.val
  ⟨i.1,after a i.2.val l, List.mem_toFinset.mpr (by
    have hi : i.2.val ∈ l := mem i
    rcases after_mem a hi with he|he
    · rw [he]
      unfold a
      change l.headD _ ∈ l
      have aux (b : List ℕ) (hb : i.2.val ∈ b) : b.headD i.2.val ∈ b := by cases b <;> simp_all
      exact aux l hi
    · exact he)⟩

include h

lemma spread (s : Flag n r → Prop) (hs : ∀ i, s i → s (rot i))
    (i j : Flag n r) (e : i.1 = j.1) (hi : s i) : s j := by
  obtain ⟨v,x⟩ := i
  obtain ⟨w,y⟩ := j
  change v = w at e
  subst w
  let t (i : ℕ) := ∃ h : i ∈ (r v).toFinset, s ⟨v,i,h⟩
  let a := (r v).headD x.val
  have ht (k : ℕ) (hk : k ∈ r v) : t k → t (after a k (r v)) := by
    rintro ⟨hx,hx'⟩
    have ha : a = (r v).headD k := by
      unfold a
      have aux (b : List ℕ) (hb : k ∈ b) : b.headD x.val = b.headD k := by
        cases b with
        | nil => simp at hb
        | cons => rfl
      exact aux _ hk
    rw [ha]
    exact ⟨(rot (n := n) (r := r) ⟨v,k,hx⟩).2.property,hs ⟨v,k,hx⟩ hx'⟩
  obtain ⟨hb,hf⟩ := propagate a t (h.orders v).1 ht
  have ha := hb ⟨x.val,List.mem_toFinset.mp x.property,x.property,hi⟩
  have e' : (r v).headD a = a := by
    have hh (l : List ℕ) (u : ℕ) : l.headD (l.headD u) = l.headD u := by cases l <;> rfl
    exact hh _ _
  obtain ⟨_,hy⟩ := hf (e'.symm ▸ ha) _ (List.mem_toFinset.mp y.property)
  exact hy

lemma injective : Function.Injective (rot (n := n) (r := r)) := by
  apply Finite.injective_iff_surjective.mpr
  intro i
  exact h.spread (Set.range rot) (fun j _ => ⟨j,rfl⟩) (rot i) i rfl ⟨i,rfl⟩

lemma onto : Function.Surjective (Sigma.fst : Flag n r → Fin n) := by
  intro x
  have : Nontrivial (Fin n) := by
    have := h.many
    exact Fintype.one_lt_card_iff_nontrivial.mp (by simpa using this)
  obtain ⟨y,e⟩ := exists_ne x
  obtain ⟨w⟩ := h.conn.preconnected x y
  cases w with
  | nil => exact (e rfl).elim
  | cons a _ => exact ⟨h.dart a,rfl⟩

lemma vertices : Cycles (rot (n := n) (r := r)) Sigma.fst :=
  ⟨h.onto,fun _ => rfl,fun s hs => h.spread s (fun i => (hs i).mpr)⟩

lemma connected : parts rot h.flip = 1 := by
  let l := fun _ : Flag n r => ()
  have hc : Parts rot h.flip l := by
    constructor
    · intro u
      have := h.many
      obtain ⟨i,_⟩ := h.onto ⟨0,by omega⟩
      exact ⟨i,rfl⟩
    · exact fun _ => rfl
    · exact fun _ => rfl
    · intro s hs ht i j _ hi
      let good (v : Fin n) := ∀ d : Flag n r, d.1 = v → s d
      have start : good i.1 := fun d e => h.vertices.single s hs i d e.symm hi
      have step' {x y : Fin n} (a : G.Adj x y) (hx : good x) : good y := by
        have sy := (ht (h.dart a)).mpr (hx _ rfl)
        exact fun d e => h.vertices.single s hs _ d e.symm sy
      have move {x y : Fin n} (w : G.Walk x y) (hx : good x) : good y := by
        induction w with
        | nil => exact hx
        | cons a _ ih => exact ih (step' a hx)
      obtain ⟨w⟩ := h.conn.preconnected i.1 j.1
      exact move w start j rfl
  rw [parts_num hc]
  simp

lemma key_inj : Function.Injective (fun i : Flag n r => key n (raw i)) := by
  intro i j e
  have a : ∀ d : Flag n r, key n (raw d) / n = d.1.val := by
    intro d
    change (n * d.1.val + d.2.val) / n = d.1.val
    have := h.many
    rw [Nat.mul_add_div (by omega : 0 < n),Nat.div_eq_of_lt (show d.2.val < n from (h.dest d).isLt),Nat.add_zero]
  have e₁ : i.1.val = j.1.val := (a i).symm.trans ((congrArg (· / n) e).trans (a j))
  apply raw_inj
  apply Prod.ext e₁
  change n * i.1.val + i.2.val = n * j.1.val + j.2.val at e
  rw [congrArg (n * ·) e₁] at e
  exact Nat.add_left_cancel e

lemma step_eq (i : Flag n r) (k : ℕ) :
    raw ((rot ∘ h.flip)^[k] i) = (step r)^[k] (raw i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (step r), ← ih]
    rfl

omit h in
lemma range_sum (f : ℕ → ℕ) (n) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset f List.nodup_range,Fin.sum_univ_eq_sum_range]
  have e : (List.range n).toFinset = Finset.range n := by ext; simp
  rw [e]

lemma total : card (Flag n r) = darts n r := by
  rw [card_sigma,darts,range_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (Fintype.card_coe (r i).toFinset).trans (List.toFinset_card_of_nodup (h.orders i).1)

omit h in
lemma count_row (l : List ℕ) (hn : l.Nodup) (a : ℕ) :
    (∑ w : {x // x ∈ l.toFinset}, if First n r (a,w.val) then 1 else 0) =
      l.countP (fun w => decide (First n r (a,w))) := by
  let f (w : ℕ) := if First n r (a,w) then 1 else 0
  rw [← Finset.sum_subtype l.toFinset (p := fun w => w ∈ l.toFinset) (fun _ => Iff.rfl) f,
    List.sum_toFinset f hn]
  clear hn
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.countP_cons,ih]
    by_cases h : First n r (a,i) <;> simp [h,f, Nat.add_comm]

lemma faces_eq : cyc (rot ∘ h.flip) = faces n r := by
  rw [count_min (h.injective.comp h.rev.injective) h.key_inj]
  rw [Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma,faces,range_sum]
  simp only [h.step_eq]
  exact Finset.sum_congr rfl fun v _ => count_row _ (h.orders v).1 v

theorem euler (he : 2 * (n + faces n r) = darts n r + 4) :
    2 * (cyc (rot (n := n) (r := r)) + cyc (rot ∘ h.flip)) =
      card (Flag n r) + 4 * parts rot h.flip := by
  rw [cycles_num h.vertices,Fintype.card_fin,h.faces_eq,h.total,h.connected]
  exact he

end Rows
end
end UniqueMaximumPlanar.Closure.Rotation


/-!
# Suppressing unused darts

Retain some marked darts in each cyclic row. Project a dart onto the
first mark met at or after it. For any partial reversal acting only on
the marks, projecting away the skipped darts preserves the vertex,
face and component counts.
-/

namespace UniqueMaximumPlanar.Closure.Rotation
noncomputable section
open Classical Fintype
variable {D T : Type} [Fintype D] [Fintype T]

structure Marks (p : D → D) (g : T → D) : Prop where
  rot : Function.Injective p
  inj : Function.Injective g
  hits : ∀ i, ∃ k : ℕ, p^[k] i ∈ Set.range g

namespace Marks

variable {p : D → D} {g : T → D} (h : Marks p g)

def distance (h : Marks p g) (i : D) : ℕ := Nat.find (h.hits i)

set_option linter.unusedSectionVars false in
lemma here (i : D) : p^[h.distance i] i ∈ Set.range g :=
  Nat.find_spec (h.hits i)

def proj (h : Marks p g) (i : D) := (h.here i).choose

lemma spec (i : D) : g (h.proj i) = p^[h.distance i] i :=
  (h.here i).choose_spec

lemma hit (x : T) : h.proj (g x) = x := by
  have he : h.distance (g x) ≤ 0 := Nat.find_min' (h.hits (g x)) (show p^[0] (g x) ∈ Set.range g from ⟨x,rfl⟩)
  apply h.inj
  rw [h.spec,Nat.eq_zero_of_le_zero he]
  rfl

lemma dist_succ (i : D) (hi : i ∉ Set.range g) : h.distance i = h.distance (p i) + 1 := by
  have hn : h.distance i ≠ 0 := by
    intro he
    have := h.here i
    rw [he] at this
    exact hi this
  have a : h.distance i ≤ h.distance (p i) + 1 := by
    apply Nat.find_min' (h.hits i)
    rw [Function.iterate_succ_apply]
    exact h.here _
  have b : h.distance (p i) ≤ h.distance i - 1 := by
    apply Nat.find_min' (h.hits (p i))
    rw [← Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ h.distance i)]
    exact h.here i
  omega

lemma skip (i : D) (hi : i ∉ Set.range g) : h.proj (p i) = h.proj i := by
  apply h.inj
  rw [h.spec,h.spec,h.dist_succ i hi,Function.iterate_succ_apply]

lemma through (s : D → Prop) (hs : ∀ i, i ∉ Set.range g → (s (p i) ↔ s i)) (i : D) :
    s (g (h.proj i)) ↔ s i := by
  generalize he : h.distance i = k
  induction k generalizing i with
  | zero =>
    rw [h.spec,he]
    rfl
  | succ k ih =>
    by_cases hi : i ∈ Set.range g
    · obtain ⟨j,rfl⟩ := hi
      rw [h.hit]
    have he' : h.distance (p i) = k := by rw [h.dist_succ i hi] at he; omega
    rw [← h.skip i hi]
    exact (ih _ he').trans (hs _ hi)

def nextMark (h : Marks p g) (x : T) := h.proj (p (g x))

lemma next_onto : Function.Surjective h.nextMark := by
  let s (i : D) := h.proj i ∈ Set.range h.nextMark
  have hf : Inv p s := by
    apply forward h.rot
    intro i hi
    by_cases hm : i ∈ Set.range g
    · obtain ⟨x,rfl⟩ := hm
      exact ⟨x,rfl⟩
    · unfold s
      rw [h.skip i hm]
      exact hi
  intro x
  have := (hf (g x)).mp (show s (p (g x)) from ⟨x,rfl⟩)
  unfold s at this
  rw [h.hit] at this
  exact this

lemma rotation {A : Type} {l : D → A} (hl : Cycles p l) :
    Cycles h.nextMark (l ∘ g) := by
  have e (i : D) : l (g (h.proj i)) = l i := by
    rw [h.spec]; exact apply_it hl.same _ _
  constructor
  · intro a
    obtain ⟨i,rfl⟩ := hl.onto a
    exact ⟨h.proj i,e i⟩
  · intro x
    exact (e _).trans (hl.same (g x))
  · intro s hs i j he hi
    have hf : Inv p (s ∘ h.proj) := by
      intro k
      by_cases hm : k ∈ Set.range g
      · obtain ⟨x,rfl⟩ := hm
        simp only [Function.comp_apply,h.hit]
        exact hs x
      · simp only [Function.comp_apply,h.skip k hm]
    have a := hl.single _ hf _ _ (show l (g i) = l (g j) from he)
    simp only [Function.comp_apply,h.hit] at a
    exact a hi

/-- Two arbitrary steps seen on the marks, each of which either
advances or waits at unmarked darts. The first step advances. -/
lemma preserve {a b : D → D} {u v : T → T} (ha : ∀ i, i ∉ Set.range g → a i = p i)
    (hb : ∀ i, i ∉ Set.range g → h.proj (b i) = h.proj i)
    (hu : ∀ x, h.proj (a (g x)) = u x) (hv : ∀ x, h.proj (b (g x)) = v x) :
    parts a b = parts u v := by
  let l := lab u v
  have hc : Parts u v l := asParts _ _
  have lift {f : D → D} {r : T → T}
      (hs : ∀ i, i ∉ Set.range g → h.proj (f i) = h.proj i)
      (hx : ∀ x, h.proj (f (g x)) = r x) (hi : ∀ x, l (r x) = l x)
      (i : D) : l (h.proj (f i)) = l (h.proj i) := by
    by_cases hm : i ∈ Set.range g
    · obtain ⟨x,rfl⟩ := hm
      rw [hx,h.hit,hi]
    rw [hs i hm]
  have goal : Parts a b (l ∘ h.proj) := by
    constructor
    · intro c
      obtain ⟨x,rfl⟩ := hc.onto c
      exact ⟨g x,congrArg l (h.hit x)⟩
    · exact lift (fun i hi => by rw [ha i hi,h.skip i hi]) hu hc.left
    · exact lift hb hv hc.right
    · intro s sa sb i j e si
      have he := h.through s (fun k hk => by rw [← ha k hk]; exact sa k)
      have su : Inv u (s ∘ g) := by
        intro x
        rw [Function.comp_apply,← hu,he]
        exact sa (g x)
      have sv : Inv v (s ∘ g) := by
        intro x
        rw [Function.comp_apply,← hv,he]
        exact sb (g x)
      exact (he j).mp (hc.single _ su sv (h.proj i) (h.proj j) e ((he i).mpr si))
  exact parts_num goal

lemma compress {q : D → D} {t : T → T} (hq : ∀ i, i ∉ Set.range g → q i = i)
    (ht : ∀ x, q (g x) = g (t x)) :
    cyc p = cyc h.nextMark ∧ cyc (p ∘ q) = cyc (h.nextMark ∘ t) ∧
    parts p q = parts h.nextMark t := by
  have perm (f : D → D) : cyc f = parts f id := by
    apply num_eq
    intro i j
    rw [cls_iff,cls_iff]
    exact ⟨fun h s a b => h s b a,fun h s a b => h s b a⟩
  refine ⟨cycles_num (h.rotation (asCycles p)) |>.symm,?_,?_⟩
  · rw [perm]
    have e : cyc (h.nextMark ∘ t) = parts (h.nextMark ∘ t) id := by
      apply num_eq
      intro i j
      rw [cls_iff,cls_iff]
      exact ⟨fun h s a b => h s b a,fun h s a b => h s b a⟩
    rw [e]
    apply h.preserve
    · intro i hi; simp [hq i hi]
    · exact fun _ _ => rfl
    · intro x; simp [ht,nextMark]
    · exact h.hit
  · apply h.preserve
    · exact fun _ _ => rfl
    · intro i hi; rw [hq i hi]
    · exact fun _ => rfl
    · intro x; rw [ht,h.hit]

end Marks
end
end UniqueMaximumPlanar.Closure.Rotation
