import Conjectures.YiboGaoWeylConvexBalance.Charts

namespace YiboGaoWeylConvexBalance.Diagram

/-! Exhaustion: each connected component is one of the indicated
finite diagrams, with a specific map preserving every matrix entry. -/

open Finset
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def Classified (M : CoxeterMatrix B) (r : B) :=
  ∃ (n : ℕ) (N : CoxeterMatrix (Fin n)), Standard N ∧ Placement M r N

namespace Ray

variable {q : Budget M} {r : B} {a b d : Ray q r}

noncomputable def star (h : Pack a b d) : Star q r where
  arm := ![a,b,d]
  disj := by
    intro i j e
    fin_cases i <;> fin_cases j
    · exact False.elim (e rfl)
    · exact h.ab
    · exact h.ad
    · exact h.ab.rev
    · exact False.elim (e rfl)
    · exact h.bd
    · exact h.ad.rev
    · exact h.bd.rev
    · exact False.elim (e rfl)
  support := by
    intro s g
    rcases h.all s g with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩

lemma Pack.done (h : Pack a b d) (chart : Charts ![a.shape,b.shape,d.shape]) :
    Classified M r := by
  have eq : ![a.shape,b.shape,d.shape] = (star h).spec := by
    funext j; fin_cases j <;> rfl
  rw [eq] at chart
  obtain ⟨n,N,k,p,f⟩ := chart
  exact ⟨n,N,k,(star h).place p f⟩

lemma nonzero (a : Ray q r) : a.shape.2 ≠ 0 := by
  change a.label ≠ 0
  unfold label
  split
  · decide
  · exact no_zero q _ _

lemma from_form {x y z : Profile} (frm : Form x y z)
    (h : Pack a b d) (u : a.shape = x) (v : b.shape = y) (w : d.shape = z) :
    Classified M r := by
  induction frm generalizing a b d with
  | swap _ ih => exact ih h.swap v u w
  | turn _ ih => exact ih h.turn.turn w u v
  | pair m hm hk =>
    have g := a.nonzero
    rw [u] at g
    change m ≠ 0 at g
    apply h.done; rw [u,v,w]; exact pair_chart m (by omega)
  | path i j => apply h.done; rw [u,v,w]; exact path_chart i j
  | end4 i => apply h.done; rw [u,v,w]; exact end_chart i
  | fork i hi => apply h.done; rw [u,v,w]; exact fork_chart i hi
  | start4 => apply h.done; rw [u,v,w]; exact start4_chart
  | f => apply h.done; rw [u,v,w]; exact f_chart
  | h3 => apply h.done; rw [u,v,w]; exact h3_chart
  | h4 => apply h.done; rw [u,v,w]; exact h4_chart
  | e6 => apply h.done; rw [u,v,w]; exact e6_chart
  | e7 => apply h.done; rw [u,v,w]; exact e7_chart
  | e8 => apply h.done; rw [u,v,w]; exact e8_chart

end Ray

theorem exhaustion [Fintype B] [Finite W] (cs : CoxeterSystem M W) (x : B) :
    Classified M x := by
  classical
  obtain ⟨q⟩ := hasBudget cs
  let A := univ.filter (Linked M x)
  obtain ⟨r,hr,maximal⟩ := exists_max_image A q.x
    ⟨x,mem_filter.mpr ⟨mem_univ _,.refl _⟩⟩
  have g : Linked M x r := (mem_filter.mp hr).2
  obtain ⟨a,b,d,h⟩ := Ray.packed (q := q) (r := r) fun s e => maximal s
    (mem_filter.mpr ⟨mem_univ _,.trans _ _ _ g (.rel _ _ e)⟩)
  obtain ⟨n,N,k,e,m,f⟩ := Ray.from_form (Ray.form h) h rfl rfl rfl
  refine ⟨n,N,k,e,m,fun z => ?_⟩
  rw [f]
  exact ⟨fun p => .trans _ _ _ g p,fun p => .trans _ _ _ (.symm _ _ g) p⟩

end YiboGaoWeylConvexBalance.Diagram
