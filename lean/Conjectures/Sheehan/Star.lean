import Conjectures.Sheehan.Book

/-! # Exhaustive forget-star jobs

A job records the forgotten label, neighbours of its newly inserted
edges, and the output bag (including the padding). -/

namespace Sheehan.Sheet
open Cube Finset

def spokes (x : X) (l : List X) := l.toFinset.image fun y => ({x,y} : Bag)
def links (x : X) (l : List X) := fromEdges (l.map fun y => (x,y))

lemma pair_inj (x : X) : Function.Injective fun y => ({x,y} : Bag) := by
  intro u v eq
  change ({x,u} : Bag) = {x,v} at eq
  have ha : u ∈ ({x,v} : Bag) := by rw [← eq]; simp
  have hb : v ∈ ({x,u} : Bag) := by rw [eq]; simp
  simp at ha hb
  grind

lemma link_table {x : X} {l : List X} {B : Bag}
    (xb : x ∈ B) (nd : l.Nodup) (hs : ∀ i ∈ l, i ∈ B) :
    (links x l).1 = face (spokes x l) B ∧
    meaning (links x l).2 = table (spokes x l) B := by
  induction l with
  | nil =>
    simp only [links,List.map_nil,fromEdges,spokes,List.toFinset_nil,image_empty]
    exact ⟨by funext y; simp [face,deg],empty_rows _⟩
  | cons y l ih =>
    obtain ⟨no,nodup⟩ := List.nodup_cons.mp nd
    obtain ⟨d,r⟩ := ih nodup (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    have yb := hs y (by simp)
    have dis : Disjoint ({{x,y}} : Edges X) (spokes x l) := by
      rw [disjoint_singleton_left,spokes]
      intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      exact no (pair_inj x e ▸ List.mem_toFinset.mp hz)
    have eq : spokes x (y::l) = {{x,y}} ∪ spokes x l := by simp [spokes]
    have se : LocalTo B ({{x,y}} ∪ spokes x l) := by
      rw [← eq]
      intro e he
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he
      exact insert_subset xb (singleton_subset_iff.mpr (hs z (List.mem_toFinset.mp hz)))
    have sep : ∀ i ∉ B, deg ({{x,y}} : Edges X) i = 0 ∨ deg (spokes x l) i = 0 :=
      fun i hi => .inl (deg_zero.mpr fun e he ie => hi (se e (mem_union_left _ he) ie))
    have fe : face ({{x,y}} : Edges X) B = endpoints x y := by
      funext i
      rw [face,deg,card_filter,sum_singleton]
      simp only [endpoints,mem_insert,mem_singleton]
      split_ifs <;> grind
    rw [eq,face_union dis,table_union dis (internal_done se) sep]
    unfold links at *
    simp only [List.map_cons,fromEdges,d,cross_ok,r,edge_rows xb yb,fe,and_self]

structure StarJob where
  center : X
  neighbours : List X
  bag : List X

def jobs (a : Block) : List StarJob :=
  a.bag.flatMap fun x =>
    let c := a.bag.erase x
    let opts := c.filter fun i => a.d i < 4
    let rest := (List.finRange 6).filter fun i => !(a.bag.contains i)
    (opts.sublists.filter fun l => a.d x + l.length == 4).flatMap fun l =>
      rest.sublists.map fun pad => ⟨x,l,c ++ pad⟩

def launch (a : Block) (j : StarJob) (o : Offer) :=
  let v := links j.center j.neighbours
  let d := a.d + v.1
  let z := fun i => if j.bag.contains i then d i else 0
  issue catalogue j.bag z o (unary a.main.width j.bag d a.main.rows v.2)

private lemma exists_job {a : Block} {x : X} {B C : Bag} {K : Edges X}
    (eq : a.boundary = insert x C) (sub : C ⊆ B) (nx : x ∉ B)
    (sk : Simple K) (shape : ∀ e ∈ K, x ∈ e ∧ e ⊆ insert x C)
    (full : a.d x + deg K x = 4) (lim : ∀ y, trim B (a.d + face K (insert x C)) y ≤ 4) :
    ∃ j ∈ jobs a, j.bag.toFinset = B ∧
      (links j.center j.neighbours).1 = face K (insert x C) ∧
      meaning (links j.center j.neighbours).2 = table K (insert x C) := by
  let c := a.bag.erase x
  let opts := c.filter fun i => a.d i < 4
  let rest := (List.finRange 6).filter fun i => !(a.bag.contains i)
  let pad := rest.filter (fun i => decide (i ∈ B))
  let l := opts.filter (fun y => decide (({x,y} : Bag) ∈ K))
  have mem (i) : i ∈ a.bag ↔ i = x ∨ i ∈ C := by
    rw [← List.mem_toFinset,show a.bag.toFinset = _ from eq,mem_insert]
  have mc (i) : i ∈ c ↔ i ∈ C := by
    unfold c; rw [(bag_nd a).mem_erase_iff,mem]
    have : i ∈ C → i ≠ x := fun m e => nx (e ▸ sub m)
    tauto
  have mo (i) : i ∈ opts ↔ i ∈ C ∧ a.d i < 4 := by simp [opts,mc]
  have ml (i) : i ∈ l ↔ (i ∈ C ∧ a.d i < 4) ∧ ({x,i} : Bag) ∈ K := by simp [l,mo]
  have nd : l.Nodup := List.Nodup.filter _ (List.Nodup.filter _ ((bag_nd a).erase x))
  have ks : spokes x l = K := by
    ext e
    rw [spokes,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ((ml i).mp (List.mem_toFinset.mp hi)).2
    · intro he
      have ex : ∃ y, y ≠ x ∧ ({x,y} : Bag) = e := by
        obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (sk e he)
        rcases mem_insert.mp (shape _ he).1 with h|h
        · exact ⟨j,by grind,by rw [h]⟩
        · rw [mem_singleton] at h; exact ⟨i,by grind,by rw [h,pair_comm]⟩
      obtain ⟨i,ne,rfl⟩ := ex
      have ic := (mem_insert.mp ((shape _ he).2 (show i ∈ ({x,i} : Bag) by simp))).resolve_left ne
      have p := deg_pos.mpr (show ∃ e ∈ K, i ∈ e from ⟨_,he,by simp⟩)
      have t := lim i
      simp only [trim,ite_eq_left (sub ic),Pi.add_apply,face,
        ite_eq_left (mem_insert_of_mem ic : i ∈ insert x C)] at t
      exact ⟨i,List.mem_toFinset.mpr ((ml i).mpr ⟨⟨ic,by omega⟩,he⟩),rfl⟩
  have count : deg K x = l.length := by
    rw [← ks,deg,filter_true_of_mem]
    · rw [spokes,card_image_of_injective _ (pair_inj x),List.toFinset_card_of_nodup nd]
    · intro e he; rw [ks] at he; exact (shape e he).1
  have act := link_table (x := x) (B := insert x C) (mem_insert_self ..) nd
    (fun i hi => mem_insert_of_mem (((ml i).mp hi).1.1))
  rw [ks] at act
  refine ⟨⟨x,l,c ++ pad⟩,?_,?_,act⟩
  · rw [jobs]
    refine List.mem_flatMap.mpr ⟨x,(mem _).mpr (.inl rfl),?_⟩
    exact List.mem_flatMap.mpr ⟨l,List.mem_filter.mpr
      ⟨List.mem_sublists.mpr (show l.Sublist opts from List.filter_sublist),
        beq_iff_eq.mpr (by rw [← count]; exact full)⟩,List.mem_map.mpr
      ⟨pad,List.mem_sublists.mpr (show pad.Sublist rest from List.filter_sublist),rfl⟩⟩
  · ext y
    simp [pad,rest,mc,mem]
    have : y ∈ C → y ∈ B := fun hy => sub hy
    grind

theorem jobs_suffice {a : Block} (h : ∀ j ∈ jobs a, ∃ o, launch a j o) :
    ∀ q, In a.main q → Spoke (entries catalogue) a.boundary a.d q := by
  rintro _ ⟨i,hi,rfl⟩ B C x K eq _ sub nx sk shape full lim
  obtain ⟨j,hj,b,s,t⟩ := exists_job eq sub nx sk shape full lim
  obtain ⟨o,ho⟩ := h j hj
  dsimp only [launch] at ho
  have e : (fun y => if j.bag.contains y then
      (a.d + (links j.center j.neighbours).1) y else 0) = trim B (a.d + face K (insert x C)) := by
    funext y; rw [← b]; simp [trim,s]
  rw [e] at ho
  have ok := issue_ok ho i
  rw [s,unary,clean_ok,project_ok,b] at ok
  refine CapEq.transfer ?_ ok
  have g := mul_ok (a.d + face K (insert x C)) a.main.rows
    (copyRows a.main.width (links j.center j.neighbours).2) i
  rw [copy_ok hi,t] at g
  intro f; unfold screen rebag Panel.atCol
  exact g _

end Sheehan.Sheet
