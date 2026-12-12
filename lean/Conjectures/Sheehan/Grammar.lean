import Conjectures.Sheehan.Table

/-! # From tree decompositions to an algebra of profiles -/

namespace Sheehan
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {G H : Edges V} {B C I J : Finset V} {k : ℕ}

def part (G : Edges V) (I : Finset V) : Edges V :=
  G.filter fun e => ∃ x ∈ e, x ∈ I

lemma part_sub : part G I ⊆ G := filter_subset ..

lemma part_union : part G (I ∪ J) = part G I ∪ part G J := by
  ext e
  simp only [part,mem_union,mem_filter]
  grind

lemma part_full (x : V) (hx : x ∈ I) : deg (part G I) x = deg G x := by
  unfold deg
  congr 1
  ext e
  simp only [part,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,x,h.2,hx⟩,h.2⟩⟩

lemma part_zero (s : Sealed G I B) {x : V} (hi : x ∉ I) (hb : x ∉ B) :
    deg (part G I) x = 0 := by
  rw [deg_zero]
  intro e he hx
  obtain ⟨g,y,ye,yi⟩ := mem_filter.mp he
  exact (mem_union.mp (s e g y ye yi hx)).elim hi hb

lemma part_done (q : Regular G 4) (s : Sealed G I B) : Done (part G I) B := by
  intro x hb
  by_cases hi : x ∈ I
  · exact .inr ((part_full x hi).trans (q x))
  · exact .inl (part_zero s hi hb)

lemma parts_disjoint (s : Sealed G I B) (di : Disjoint I J) (db : Disjoint J B) :
    Disjoint (part G I) (part G J) := by
  rw [disjoint_left]
  intro e hi hj
  obtain ⟨g,x,hx,xi⟩ := mem_filter.mp hi
  obtain ⟨_,y,hy,yj⟩ := mem_filter.mp hj
  exact (mem_union.mp (s e g x hx xi hy)).elim
    (disjoint_left.mp di.symm yj) (disjoint_left.mp db yj)

lemma done_union (a : Done G B) (b : Done H B) (hd : Disjoint G H)
    (sep : ∀ x ∉ B, deg G x = 0 ∨ deg H x = 0) : Done (G ∪ H) B := by
  intro x hx
  rw [deg_union hd]
  have ha := a x hx
  have hb := b x hx
  have := sep x hx
  omega

/-- Site-independent grammar. K is the (at most four edge) star of a
forget operation, with no reference to G. -/
inductive Generated (k : ℕ) : Finset V → (V → ℕ) → Profile V → Prop
  | start {B : Finset V} : B.card ≤ k → Generated k B 0 (table ∅ B)
  | step {B C : Finset V} {x : V} {d r : V → ℕ} {p q : Profile V} {K : Edges V} :
      Generated k B d p → Generated k (insert x C) r q →
      C ⊆ B → x ∉ B → Simple K → (∀ e ∈ K, x ∈ e ∧ e ⊆ insert x C) →
      r x + deg K x = 4 →
      (∀ y, d y + trim B (r + face K (insert x C)) y ≤ 4) →
      Generated k B (d + trim B (r + face K (insert x C)))
        (merge (d + trim B (r + face K (insert x C))) p
          (rebag B (merge (r + face K (insert x C)) q (table K (insert x C)))))

private lemma gen_step {x : V} (s : Simple G) (q : Regular G 4)
    (i : Sealed G I B) (j : Sealed G J (insert x C)) (h : Sealed G (insert x J) C)
    (hi : Generated k B (face (part G I) B) (table (part G I) B))
    (hj : Generated k (insert x C) (face (part G J) (insert x C)) (table (part G J) (insert x C)))
    (hx : x ∉ B) (sc : C ⊆ B) (db : Disjoint (insert x J) B)
    (di : Disjoint I (insert x J)) :
    Generated k B (face (part G (I ∪ insert x J)) B) (table (part G (I ∪ insert x J)) B) := by
  let K := part G (insert x J) \ part G J
  have star : ∀ e ∈ K, x ∈ e ∧ e ⊆ insert x C := by
    intro e he
    obtain ⟨m,n⟩ := mem_sdiff.mp he
    obtain ⟨g,y,ye,yi⟩ := mem_filter.mp m
    have nj : ∀ z ∈ e, z ∉ J := fun z hz hj => n (mem_filter.mpr ⟨g,z,hz,hj⟩)
    have ex : y = x := (mem_insert.mp yi).resolve_right (nj y ye)
    refine ⟨ex ▸ ye,?_⟩
    intro z hz
    rcases mem_union.mp (h e g y ye yi hz) with z1|z2
    · exact mem_insert.mpr (.inl ((mem_insert.mp z1).resolve_right (nj z hz)))
    · exact mem_insert_of_mem z2
  have add : part G J ∪ K = part G (insert x J) := by
    apply union_sdiff_of_subset
    intro e he
    obtain ⟨g,y,ye,yj⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨g,y,ye,mem_insert_of_mem yj⟩
  have dk : Disjoint (part G J) K := disjoint_sdiff
  have zk : ∀ z ∉ insert x C, deg K z = 0 := by
    intro z hz
    exact deg_zero.mpr fun e he hz' => hz ((star e he).2 hz')
  have jk := done_union (part_done q j) (G := part G J) (H := K)
    (fun z hz => .inl (zk z hz)) dk (fun z hz => .inr (zk z hz))
  have ful : face (part G J) (insert x C) x + deg K x = 4 := by
    rw [face,ite_eq_left (mem_insert_self ..),← deg_union dk,add,part_full x (mem_insert_self ..),q]
  have join := parts_disjoint i di db
  have sep : ∀ z ∉ B, deg (part G I) z = 0 ∨ deg (part G (insert x J)) z = 0 := by
    intro z hz
    by_cases hm : z ∈ I
    · exact .inr (part_zero h (disjoint_left.mp di hm) (fun hz' => hz (sc hz')))
    exact .inl (part_zero i hm hz)
  have both := done_union (part_done q i)
    (show Done (part G (insert x J)) B from
      fun z hz => part_done q h z (fun hz' => hz (sc hz'))) join sep
  have move : ∀ z ∈ B, z ∉ insert x C → deg (part G (insert x J)) z = 0 :=
    fun z hz n => part_zero h (disjoint_left.mp db.symm hz)
      (fun zc => n (mem_insert_of_mem zc))
  have lim : ∀ y, face (part G (I ∪ insert x J)) B y ≤ 4 := by
    intro y
    unfold face
    split
    · exact (deg_le_of_subset part_sub y).trans (q y).le
    · omega
  rw [part_union,face_union join,face_move move,← add,face_union dk] at lim
  rw [part_union,table_union join both sep,face_union join,table_move move,
    face_move move,← add,table_union dk jk (fun z hz => .inr (zk z hz)),face_union dk]
  exact .step hi hj sc hx (fun e he => s e (part_sub (mem_sdiff.mp he).1)) star ful lim

theorem Build.generated (h : Build G k I B) (s : Simple G) (q : Regular G 4) :
    Generated k B (face (part G I) B) (table (part G I) B) := by
  induction h with
  | start h =>
    have e : part G ∅ = ∅ := by simp [part]
    rw [e,show face (∅ : Edges V) _ = 0 from by funext x; simp [face,deg]]
    exact .start h
  | step l r hx sc db di se ih jh =>
    exact gen_step s q l.facts.2.2 r.facts.2.2 se ih jh hx sc db di

end
end Sheehan
