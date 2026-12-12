import Mathlib.Algebra.BigOperators.Pi
import Conjectures.KashimaOzekiKtreeOddColoring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Backwards elimination on ordered faces

A face remains available after use. Opening a bag adds k fresh faces, in which
the new vertex occupies the vacated slot. We prove that *every* legal next
attachment is available. The coloring induction allows one virtual forest
at each face. Replacing a forest by a weaker extension relation suffices.
-/

namespace KashimaOzekiKtreeOddColoring

open Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

def CliqueOn (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y

/-- Literal induced-subgraph addition sequence of SOURCE.tex; the parameter
is the current vertex set and all adjacencies are in the final graph. -/
inductive Built (G : SimpleGraph V) (k : ℕ) : Finset V → Prop
  | start {A} : A.card = k + 1 → CliqueOn G A → Built G k A
  | step {A Q : Finset V} {v} : Built G k A → v ∉ A →
      Q ⊆ A → Q.card = k → CliqueOn G Q →
      (∀ w ∈ A, G.Adj v w ↔ w ∈ Q) → Built G k (insert v A)

def KTree (G : SimpleGraph V) [Fintype V] (k : ℕ) : Prop :=
  Built G k univ

def OddColorable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (n : ℕ) : Prop :=
  ∃ c : V → Fin n, (∀ x y, G.Adj x y → c x ≠ c y) ∧
    ∀ x, (∃ y, G.Adj x y) → OddAt G c x

abbrev Col (k : ℕ) := Fin (k+2)
abbrev Mask (k : ℕ) := Col k → ZMod 2
abbrev Rows (k : ℕ) := Fin k → Mask k
abbrev Label (k : ℕ) := Set (Rows k)
abbrev Pal (k : ℕ) := Equiv.Perm (Col k)
def slot (i : Fin k) : Col k := ⟨i.val, by omega⟩
def dot (i : Col k) : Mask k := fun j => if i = j then 1 else 0
def pushMask (p : Pal k) (s : Mask k) : Mask k := fun a => s (p.symm a)
def replace {α : Type*} (q : Fin k → α) (v : α) (i j : Fin k) :=
  if j = i then v else q j

def roots : Mask k := ∑ i : Fin k, dot (slot i)
def base (i : Fin k) : Mask k := ∑ j : Fin k, if j = i then 0 else dot (slot j)

/-- Obligations discharged when eliminating one center. The old label is
kept on the parent face; each child label uses its own palette permutation. -/
def OpenBag (old : Label k) (kids : Fin k → Label k) (b : Rows k) : Prop :=
  ∃ (a : Col k) (p : Fin k → Pal k) (s : Rows k) (t : Fin k → Rows k),
    (∀ i, a ≠ slot i) ∧
    (∀ i j, p i (slot j) = replace slot a i j) ∧ s ∈ old ∧ (∀ i, t i ∈ kids i) ∧
    roots + (∑ i, pushMask (p i) (t i i)) ≠ 0 ∧
    ∀ j, b j + s j + dot a +
      (∑ i, if j = i then 0 else pushMask (p i) (t i j)) ≠ 0

structure Closure (k : ℕ) where
  table : Set (Label k)
  empty : {0} ∈ table
  terminal : ∀ L ∈ table, ∃ s ∈ L, ∀ i, base i + s i ≠ 0
  insertBag : ∀ L ∈ table, ∀ K : Fin k → Label k, (∀ i, K i ∈ table) →
    ∃ R ∈ table, ∀ b : Rows k, (∃ r ∈ R, ∀ i, b i + r i ≠ 0) → OpenBag L K b

abbrev Face (V : Type*) (k : ℕ) := Fin k → V

def Faces {I : Type} (G : SimpleGraph V) (A : Finset V) (q : I → Face V k) : Prop :=
  (∀ i, Function.Injective (q i)) ∧ (∀ i j, q i j ∈ A) ∧
    ∀ Q ⊆ A, Q.card = k → CliqueOn G Q → ∃ i, Q = univ.image (q i)

def more {I : Type} (q : I → Face V k) (l : I) (v : V) : I ⊕ Fin k → Face V k :=
  Sum.elim q (replace (q l) v)

theorem more_faces {I : Type} {q : I → Face V k} {A : Finset V} {v : V}
    (h : Faces G A q) (l : I) (hv : v ∉ A)
    (adj : ∀ w ∈ A, G.Adj v w ↔ w ∈ univ.image (q l)) :
    Faces G (insert v A) (more q l v) := by
  have hn (i) : q l i ≠ v := fun e => hv (e ▸ h.2.1 l i)
  refine ⟨?_, ?_, ?_⟩
  · rintro (i|i)
    · exact h.1 i
    · change Function.Injective (replace (q l) v i)
      intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        simp_all [replace, (h.1 l).eq_iff, Ne.symm (hn _)]
  · rintro (i|i) j
    · exact mem_insert_of_mem (h.2.1 i j)
    · change replace (q l) v i j ∈ _
      unfold replace
      split
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (h.2.1 l j)
  intro Q hs hc hQ
  by_cases vm : v ∈ Q
  · have sub : Q.erase v ⊆ univ.image (q l) := by
      intro x hx
      obtain ⟨ne, mem⟩ := mem_erase.mp hx
      exact (adj x ((mem_insert.mp (hs mem)).resolve_left ne)).mp (hQ _ vm _ mem ne.symm)
    have card : (univ.image (q l)).card = k := by
      rw [card_image_of_injective _ (h.1 l), card_univ, Fintype.card_fin]
    have pos := card_pos.mpr ⟨v,vm⟩
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (univ.image (q l) \ Q.erase v).card by
      rw [card_sdiff_of_subset sub, card, card_erase_of_mem vm]; omega)
    obtain ⟨hx, notin⟩ := mem_sdiff.mp hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    refine ⟨.inr i, eq_of_subset_of_card_le ?_ ?_⟩
    · intro w hw
      by_cases e : w = v
      · exact mem_image.mpr ⟨i, mem_univ _, by simp [more, replace, e]⟩
      obtain ⟨j, -, rfl⟩ := mem_image.mp (sub (mem_erase.mpr ⟨e, hw⟩))
      have ji : j ≠ i := by rintro rfl; exact notin (mem_erase.mpr ⟨e, hw⟩)
      exact mem_image.mpr ⟨j, mem_univ _, by simp [more, replace, ji]⟩
    · simpa [hc] using (card_image_le (s := (univ : Finset (Fin k)))
        (f := more q l v (.inr i)))
  · obtain ⟨i, hi⟩ := h.2.2 Q (by
      intro x hx
      exact (mem_insert.mp (hs hx)).resolve_left (by rintro rfl; exact vm hx)) hc hQ
    exact ⟨.inl i, hi⟩


variable [DecidableRel G.Adj]
def mass (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (c : V → Col k) (v : V) : Mask k :=
  ∑ w ∈ A, if G.Adj v w then dot (c w) else 0

def part (q : Face V k) (p : Pal k) (s : Rows k) (v : V) : Mask k :=
  ∑ j : Fin k, if v = q j then pushMask p (s j) else 0

theorem on_face {q : Face V k} (h : Function.Injective q) (p : Pal k) (s : Rows k)
    (i : Fin k) : part q p s (q i) = pushMask p (s i) := by
  simp [part, h.eq_iff]

theorem off_face {q : Face V k} (h : ∀ i, v ≠ q i) (p : Pal k) (s : Rows k) :
    part q p s v = 0 := by simp [part, h]

def liftPal (p : Pal k) : Mask k ≃+ Mask k where
  toFun := pushMask p
  invFun := pushMask p.symm
  left_inv := by intro m; ext a; simp [pushMask]
  right_inv := by intro m; ext a; simp [pushMask]
  map_add' := by intros; rfl

theorem lift_dot (p : Pal k) (x : Col k) : liftPal p (dot x) = dot (p x) := by
  funext a
  change (if x = p.symm a then _ else _) = _
  simp [dot, Equiv.eq_symm_apply]

variable {I : Type} [Fintype I]

def Valid (D : Closure k) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (q : I → Face V k) : Prop :=
  ∀ L : I → Label k, (∀ i, L i ∈ D.table) →
    ∃ (c : V → Col k) (p : I → Pal k) (s : I → Rows k),
      (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → c x ≠ c y) ∧
      (∀ i j, c (q i j) = p i (slot j)) ∧ (∀ i, s i ∈ L i) ∧
      ∀ x ∈ A, mass G A c x + (∑ i, part (q i) (p i) (s i) x) ≠ 0

set_option maxHeartbeats 1200000 in
theorem grow {D : Closure k} {A : Finset V} {q : I → Face V k} {v : V}
    (h : Faces G A q) (val : Valid D G A q) (l : I) (hv : v ∉ A)
    (adj : ∀ w ∈ A, G.Adj v w ↔ w ∈ univ.image (q l)) :
    Valid D G (insert v A) (more q l v) := by
  classical
  intro L hL
  obtain ⟨R, hR, step⟩ := D.insertBag _ (hL (.inl l)) (fun i => L (.inr i))
    (fun i => hL _)
  let L' := fun i => if i = l then R else L (.inl i)
  obtain ⟨c,p,s,prop,col,hs,odd⟩ := val L' (by intro i; unfold L'; split; exact hR; apply hL)
  let f := q l
  let e := liftPal (p l)
  let b := fun x => mass G A c x + ∑ i ∈ univ.erase l, part (q i) (p i) (s i) x
  have ok (x) (hx : x ∈ A) : b x + part f (p l) (s l) x ≠ 0 := by
    unfold b f
    rw [add_assoc, sum_erase_add _ _ (mem_univ l)]
    exact odd _ hx
  obtain ⟨a,r,u,t,ha,hr,hu,ht,center,root⟩ := step (fun j => e.symm (b (f j))) (by
    refine ⟨s l, by simpa [L'] using hs l, ?_⟩
    intro j he
    have H := ok (q l j) (h.2.1 l j)
    unfold f at H
    rw [on_face (h.1 l)] at H
    apply H
    have H2 := congrArg e he
    rw [map_add, AddEquiv.apply_symm_apply, map_zero] at H2
    exact H2)
  let d := Function.update c v (p l a)
  let P := Sum.elim p (fun i => (r i).trans (p l))
  let S := Sum.elim (fun i => if i = l then u else s i) t
  have nv (w) (hw : w ∈ A) : w ≠ v := by rintro rfl; contradiction
  have dc (w) (hw : w ∈ A) : d w = c w := Function.update_of_ne (nv w hw) _ _
  have dv : d v = p l a := by simp [d]
  have fresh (i j) := nv _ (h.2.1 i j)
  have dn (y) (hy : y ∈ A) (he : G.Adj v y) : d v ≠ d y := by
    obtain ⟨j, -, rfl⟩ := mem_image.mp ((adj _ hy).mp he)
    rw [dv, dc _ hy, col]
    exact (p l).injective.ne (ha j)
  refine ⟨d,P,S,?_,?_,?_,?_⟩
  · intro x hx y hy he
    rcases mem_insert.mp hx with ex|mx <;> rcases mem_insert.mp hy with ey|my
    · subst x; subst y
      exact (he.ne rfl).elim
    · subst x; exact dn _ my he
    · subst y; exact (dn _ mx he.symm).symm
    rw [dc _ mx, dc _ my]
    exact prop _ mx _ my he
  · rintro (i|i) j
    · exact (dc _ (h.2.1 i j)).trans (col i j)
    · change d (replace f v i j) = p l (r i (slot j))
      rw [hr]
      by_cases ji : j = i
      · simpa [replace, ji] using dv
      · simp [replace, ji, f, dc _ (h.2.1 l j), col]
  · rintro (i|i)
    · by_cases hi : i = l
      · subst i; exact (show (if l = l then u else s l) ∈ L (.inl l) by simpa)
      · simpa [S,hi,L'] using hs i
    · exact ht i
  have mm (x) : mass G (insert v A) d x = mass G A c x +
      (if G.Adj x v then dot (p l a) else 0) := by
    unfold mass
    rw [sum_insert hv, dv, add_comm]
    congr 1
    exact sum_congr rfl fun w hw => by rw [dc _ hw]
  have old (x) : (∑ i, part (q i) (p i) (S (.inl i)) x) =
      (∑ i ∈ univ.erase l, part (q i) (p i) (s i) x) + part f (p l) u x := by
    rw [← sum_erase_add _ _ (mem_univ l)]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [S,(mem_erase.mp hi).1]
    · simp [S,f]
  let g := replace f v
  have gi (i) : Function.Injective (g i) := (more_faces h l hv adj).1 (.inr i)
  let z := fun i x => part (g i) ((r i).trans (p l)) (t i) x
  have zi (i j) : z i (g i j) = e (pushMask (r i) (t i j)) :=
    on_face (gi i) _ _ j
  intro x hx
  rw [Fintype.sum_sum_type]
  change mass _ _ _ _ + ((∑ i, part (q i) (p i) (S (.inl i)) x) + ∑ i, z i x) ≠ 0
  rw [old,mm]
  rcases mem_insert.mp hx with ex|hx
  · subst x
    have vm : mass G A c v = e roots := by
      unfold mass roots
      rw [← sum_filter, show A.filter (G.Adj v) = univ.image f from by
        ext w
        rw [mem_filter]
        exact ⟨fun h => (adj w h.1).mp h.2, fun hw => by
          obtain ⟨j,-,rfl⟩ := mem_image.mp hw
          exact ⟨h.2.1 l j, (adj _ (h.2.1 l j)).mpr hw⟩⟩,
        sum_image (h.1 l).injOn, map_sum]
      exact sum_congr rfl fun j _ => (congrArg dot (col l j)).trans (lift_dot _ _).symm
    have zv (i) : z i v = e (pushMask (r i) (t i i)) := by
      simpa only [g, replace, ↓reduceIte] using zi i i
    have oo (i) (m) : part (q i) (p i) m v = 0 :=
      off_face (fun j => (fresh i j).symm) _ _
    simp only [vm, f, oo, zv, SimpleGraph.irrefl, ↓reduceIte, sum_const_zero, add_zero, zero_add]
    rw [← map_sum, ← map_add]
    exact (map_ne_zero_iff e e.injective).mpr center
  by_cases xf : x ∈ univ.image f
  · have ad : G.Adj x v := ((adj _ hx).mpr xf).symm
    obtain ⟨j, -, rfl⟩ := mem_image.mp xf
    have zj (i) : z i (f j) = e (if j = i then 0 else pushMask (r i) (t i j)) := by
      by_cases ji : j = i
      · subst i
        simp only [↓reduceIte, map_zero]
        apply off_face
        intro w
        by_cases wj : w = j
        · simpa [g, replace, wj, f] using fresh l j
        · simp [g, replace, wj, f, (h.1 l).eq_iff, Ne.symm wj]
      · simpa only [g, replace, ji, ↓reduceIte] using zi i j
    simp only [ad, ↓reduceIte, on_face (show Function.Injective f from h.1 l)]
    simp_rw [zj]
    rw [← map_sum]
    have H := (map_ne_zero_iff e e.injective).mpr (root j)
    simp only [map_add, AddEquiv.apply_symm_apply] at H
    rw [show e (dot a) = dot (p l a) from lift_dot _ _] at H
    change b (f j) + pushMask (p l) (u j) + _ + _ ≠ 0 at H
    unfold b at H
    convert H using 1
    ac_rfl
  · have na : ¬ G.Adj x v := fun a => xf ((adj _ hx).mp a.symm)
    have nf (j) : x ≠ f j := fun e => xf (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
    have zx (i) : z i x = 0 := by
      apply off_face
      intro j
      unfold g replace
      split
      · exact nv _ hx
      · exact nf j
    have H := ok x hx
    rw [off_face nf] at H
    simpa [na, off_face nf, zx, b] using H


def Ready (D : Closure k) (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  ∃ (I : Type) (_ : Fintype I) (q : I → Face V k), Faces G A q ∧ Valid D G A q

theorem ready_clique (D : Closure k) {A : Finset V} (hc : A.card = k)
    (cl : CliqueOn G A) : Ready D G A := by
  let e := A.equivFin.trans (finCongr hc)
  let f : Face V k := fun i => e.symm i
  have inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have mem (i) : f i ∈ A := (e.symm i).property
  have im : A = univ.image f := (eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun i _ => mem i))
    (by rw [hc, card_image_of_injective _ inj, card_univ, Fintype.card_fin])).symm
  refine ⟨Unit, inferInstance, fun _ => f, ⟨fun _ => inj, fun _ => mem, ?_⟩, ?_⟩
  · intro Q hs hq _
    exact ⟨(), (eq_of_subset_of_card_le hs (by omega)).trans im⟩
  intro L hL
  obtain ⟨s, hs, ho⟩ := D.terminal _ (hL ())
  let c : V → Col k := fun x => if h : x ∈ A then slot (e ⟨x,h⟩) else ⟨k,by omega⟩
  have cf (i) : c (f i) = slot i := by simp [c, f]
  refine ⟨c, fun _ => Equiv.refl _, fun _ => s, ?_, fun _ => cf, fun i => by cases i; exact hs, ?_⟩
  · intro x hx y hy a eq
    simp only [c, hx, hy, ↓reduceDIte] at eq
    have ce : e ⟨x,hx⟩ = e ⟨y,hy⟩ := Fin.ext (congrArg (@Fin.val (k+2)) eq)
    exact a.ne (congrArg Subtype.val (e.injective ce))
  intro x hx
  obtain ⟨i,-,rfl⟩ := mem_image.mp (show x ∈ univ.image f from im ▸ hx)
  have mm : mass G A c (f i) = base i := by
    unfold mass base
    rw [im, sum_image inj.injOn]
    apply sum_congr rfl
    intro j _
    rw [cf]
    by_cases h : j = i
    · simp [h]
    · simp [h, cl _ (mem i) _ (mem j) (inj.ne (Ne.symm h))]
  simp only [mm, Fintype.sum_unique, on_face inj]
  exact ho i

theorem ready_step {D : Closure k} {A Q : Finset V} {v : V}
    (val : Ready D G A) (hv : v ∉ A) (sub : Q ⊆ A) (hc : Q.card = k) (cl : CliqueOn G Q)
    (adj : ∀ w ∈ A, G.Adj v w ↔ w ∈ Q) : Ready D G (insert v A) := by
  obtain ⟨I, inst, q, h, hV⟩ := val
  obtain ⟨i,rfl⟩ := h.2.2 Q sub hc cl
  exact ⟨_, inferInstanceAs (Fintype (I ⊕ Fin k)), more q i v,
    more_faces h i hv adj, grow h hV i hv adj⟩

theorem built_ready (D : Closure k) {A : Finset V} (h : Built G k A) : Ready D G A := by
  induction h with
  | @start A hc cl =>
    obtain ⟨v,hv⟩ := card_pos.mp (show A.card > 0 by omega)
    have hQ : CliqueOn G (A.erase v) :=
      fun x hx y hy => cl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    have card : (A.erase v).card = k := by rw [card_erase_of_mem hv]; omega
    have := ready_step (ready_clique D card hQ) (notMem_erase v A) (Subset.refl _) card hQ
      (fun w hw => iff_of_true (cl v hv w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm) hw)
    rwa [insert_erase hv] at this
  | step _ hv hs hc cl ha ih => exact ready_step ih hv hs hc cl ha

/-- Finite closure implies the all-orders theorem without any graph encoding hypothesis. -/
theorem Closure.color [Fintype V] (D : Closure k) (h : KTree G k) :
    OddColorable G (k+2) := by
  obtain ⟨I, inst, q, _, H⟩ := built_ready D h
  obtain ⟨c,p,s,hc,_,hs,ho⟩ := H (fun _ => {0}) (fun _ => D.empty)
  refine ⟨c, fun x y => hc x (mem_univ _) y (mem_univ _), fun x _ => ?_⟩
  have mass_ne : mass G univ c x ≠ 0 := by
    have sz : ∀ i, s i = 0 := fun i => hs i
    have pz (i) : part (q i) (p i) (s i) x = 0 := by
      rw [sz]; simp [part, show pushMask (p i) 0 = 0 from rfl]
    simpa [pz] using ho x (mem_univ _)
  by_contra hn
  apply mass_ne
  funext a
  have val : mass G univ c x a = (multiplicity G c univ x a : ZMod 2) := by
    unfold mass multiplicity
    rw [sum_apply]
    have he (S : Finset V) : (S.card : ZMod 2) = ∑ _w ∈ S, (1 : ZMod 2) := by simp
    rw [he, sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases hw : G.Adj x w <;> simp [hw, dot]
  rw [val, Pi.zero_apply, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hna : multiplicity G c univ x a % 2 ≠ 1 := fun e => hn ⟨a,e⟩
  omega

end KashimaOzekiKtreeOddColoring
