import Conjectures.FiveRegular.Graph
import Conjectures.FiveRegular.Rules

namespace FiveRegular.Graph
open List
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (G : Graph V E)

omit [Fintype E] in
private theorem rem_mem {a b : Finset E} {g x : List E} (e : E)
    (hg : g.Perm (a ∩ b).toList) (hx : (g ++ x).Perm a.toList) :
    e ∈ x ↔ e ∈ a ∧ e ∉ b := by
  have he : e ∈ g ↔ e ∈ a ∧ e ∈ b := by
    rw [hg.mem_iff, Finset.mem_toList, Finset.mem_inter]
  have h : e ∈ g ∨ e ∈ x ↔ e ∈ a := by
    rw [← mem_append, hx.mem_iff, Finset.mem_toList]
  have hn := (nodup_append.mp (hx.nodup_iff.mpr a.nodup_toList)).2.2
  have : e ∈ g → e ∉ x := fun i j => hn e i e j rfl
  grind

omit [Fintype V] in
/-- Turn the list-level gluing condition into a colouring on the union.
The colours agree on each shared edge, not just as multisets. -/
theorem link {s t : Finset V} (hd : _root_.Disjoint s t) :
    Link (G.lang s) (G.lang t) (G.lang (s ∪ t)) (G.cut s).toList (G.cut t).toList
      (G.cut (s ∪ t)).toList (G.cut s ∩ G.cut t).toList := by
  refine ⟨Finset.nodup_toList _, ?_, ?_, ?_⟩
  · intro e he
    exact Finset.mem_toList.mpr (Finset.mem_inter.mp (Finset.mem_toList.mp he)).1
  · intro e he
    exact Finset.mem_toList.mpr (Finset.mem_inter.mp (Finset.mem_toList.mp he)).2
  intro g x y hg hx hy
  have mx := fun e => rem_mem e hg hx
  have my := fun e => rem_mem e (show g.Perm (G.cut t ∩ G.cut s).toList by
    rwa [Finset.inter_comm]) hy
  constructor
  · have nx := (nodup_append.mp (hx.nodup_iff.mpr (Finset.nodup_toList _))).2.1
    have ny := (nodup_append.mp (hy.nodup_iff.mpr (Finset.nodup_toList _))).2.1
    have nd : (x ++ y).Nodup := by
      refine nodup_append.mpr ⟨nx,ny,?_⟩
      rintro e he _ he' rfl
      exact ((mx e).mp he).2 ((my e).mp he').1
    apply (perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr
    intro e
    rw [mem_append, mx, my, Finset.mem_toList, G.cut_union hd]
  rintro z u v ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ len
  rw [map_append] at ea eb
  obtain ⟨ea,eax⟩ := append_inj ea (by rw [length_map, len])
  obtain ⟨eb,eby⟩ := append_inj eb (by rw [length_map, len])
  let c (e : E) := if G.src e ∈ s ∨ G.dst e ∈ s then a e else b e
  have ca (e : E) (h : G.src e ∈ s ∨ G.dst e ∈ s) : c e = a e := by simp [c,h]
  have cb (e : E) (h : G.src e ∈ t ∨ G.dst e ∈ t) : c e = b e := by
    unfold c
    split
    · apply map_inj_left.mp (ea.trans eb.symm)
      rw [hg.mem_iff, Finset.mem_toList, Finset.mem_inter, mem_cut, mem_cut]
      have h₁ : G.src e ∈ s → G.src e ∉ t := fun i => Finset.disjoint_left.mp hd i
      have h₂ : G.dst e ∈ s → G.dst e ∉ t := fun i => Finset.disjoint_left.mp hd i
      grind
    · rfl
  refine ⟨c,?_,?_⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · suffices (G.star w).toList.map c = (G.star w).toList.map a by rw [this]; exact ha w h
      apply map_inj_left.mpr
      intro e he
      simp only [Finset.mem_toList, mem_star] at he
      apply ca
      grind
    · suffices (G.star w).toList.map c = (G.star w).toList.map b by rw [this]; exact hb w h
      apply map_inj_left.mpr
      intro e he
      simp only [Finset.mem_toList, mem_star] at he
      apply cb
      grind
  · rw [map_append, ← eax, ← eby]
    congr 1
    · apply map_inj_left.mpr
      intro e he
      have H := (G.mem_cut.mp ((mx e).mp he).1)
      apply ca
      grind
    · apply map_inj_left.mpr
      intro e he
      have H := (G.mem_cut.mp ((my e).mp he).1)
      apply cb
      grind

def good (s : Finset V) := Wins (G.lang s) (G.cut s).toList

omit [Fintype V] in
theorem leaf_good (reg : G.Regular 5) (v : V) : G.good {v} := by
  let l := (G.star v).toList
  have len : l.length = 5 := (Finset.length_toList _).trans (reg v)
  have eql : l.map (fun e => l.idxOf e) = palette := by
    apply List.ext_getElem
    · simp [len,palette]
    intro i hi hj
    unfold palette at hj ⊢
    rw [getElem_map, getElem_range]
    exact (G.star v).nodup_toList.idxOf_getElem _ _
  unfold good Wins
  rw [cut_single, Finset.length_toList, reg]
  refine ⟨l,.refl _,1,by decide,?_⟩
  intro i w hw hb
  have hw' : w ∈ used 1 (dict 5) := mem_used.mpr ⟨i,hw,hb⟩
  change w ∈ [palette] at hw'
  rw [mem_singleton] at hw'
  subst w
  refine ⟨fun e => l.idxOf e,?_,eql⟩
  intro u hu
  rw [Finset.mem_singleton] at hu
  subst u
  change (l.map _).Perm _
  rw [eql]

theorem merge_good (conn : G.Connected 5) {s t : Finset V}
    (bs : G.Branch 7 s) (bt : G.Branch 7 t)
    (hd : _root_.Disjoint s t) (hk : (G.cut (s ∪ t)).card ≤ 7)
    (h : s ∪ t ≠ Finset.univ) (hs : G.good s) (ht : G.good t)
    (ord : (G.cut t).card ≤ (G.cut s).card) : G.good (s ∪ t) := by
  have cs := conn s bs.nonempty (by intro e; apply h; simp [e])
  have ct := conn t bt.nonempty (by intro e; apply h; simp [e])
  have cu := conn _ (bs.nonempty.mono Finset.subset_union_left) h
  have eq := G.size_union hd
  exact width_rule _ _ _ ord cs bs.width ct bt.width cu hk (by omega)
    (G.stable s) (G.stable t) (G.stable _) (G.link hd)
    (Finset.length_toList _) (Finset.length_toList _) (Finset.length_toList _)
    (by rw [Finset.length_toList]; omega) hs ht

theorem branch_good (reg : G.Regular 5) (conn : G.Connected 5)
    {s : Finset V} (b : G.Branch 7 s) (h : s ≠ Finset.univ) : G.good s := by
  induction b with
  | leaf v _ => exact G.leaf_good reg v
  | @fork s t bs bt hd hk ih jh =>
    have hs := ih (by intro e; apply h; simp [e])
    have ht := jh (by intro e; apply h; simp [e])
    rcases le_total (G.cut t).card (G.cut s).card with o | o
    · exact G.merge_good conn bs bt hd hk h hs ht o
    · rw [Finset.union_comm] at hk h ⊢
      exact G.merge_good conn bt bs hd.symm hk h ht hs o

/-- The carving obstruction, with no bound on graph order. -/
theorem carving (reg : G.Regular 5) (conn : G.Connected 5) (tree : G.CarvingAtMost 7) :
    G.Colorable := by
  rcases tree with he | ⟨v,_,b⟩
  · exact ⟨fun _ => 0, fun v => isEmptyElim v⟩
  have h := G.branch_good reg conn b (by
    intro e
    have H : v ∈ (Finset.univ.erase v : Finset V) := e.symm ▸ Finset.mem_univ v
    simp at H)
  unfold good Wins at h
  rw [cut_erase, Finset.length_toList, reg] at h
  obtain ⟨l,hl,a,ha,fa⟩ := h
  change a ∈ [1] at ha
  rw [mem_singleton] at ha
  subst a
  obtain ⟨c,hc,ec⟩ := fa 0 palette rfl (by decide)
  refine ⟨c,?_⟩
  intro u _
  by_cases hu : u = v
  · subst u
    rw [← ec]
    exact hl.symm.map _
  · exact hc u (by simp [hu])

end FiveRegular.Graph
