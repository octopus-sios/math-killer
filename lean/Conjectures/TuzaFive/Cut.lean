import Conjectures.TuzaFive.Stability

/-! ## Peeling mixed triangles while maintaining local optimality -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

/-- The noncrossing edges of a cut. -/
def internal (G : Ed V) (X : Finset V) := G \ cross X (univ \ X)
def outside (G : Ed V) (X : Finset V) := G ∩ cross X (univ \ X)

@[simp] theorem mem_internal {X : Finset V} :
    s(x,y) ∈ internal G X ↔ s(x,y) ∈ G ∧ (x ∈ X ↔ y ∈ X) := by
  simp [internal];tauto
@[simp] theorem mem_outside {X : Finset V} :
    s(x,y) ∈ outside G X ↔ s(x,y) ∈ G ∧ ¬ (x ∈ X ↔ y ∈ X) := by
  simp [outside];tauto

theorem cut_size (G : Ed V) (X : Finset V) : #(internal G X) + #(outside G X) = #G :=
  card_sdiff_add_card_inter _ _

def Opt (G : Ed V) (X : Finset V) := ∀ U, #(internal G X) ≤ #(internal G U)

theorem opt_ex (G : Ed V) : ∃ X, Opt G X := by
  obtain ⟨X,_,k⟩ := exists_min_image (univ : Finset (Finset V)) (fun X => #(internal G X))
    ⟨∅,mem_univ _⟩
  exact ⟨X,fun Y => k Y (mem_univ _)⟩

theorem cut_cover (G : Ed V) (X : Finset V) : cv G ≤ #(internal G X) := by
  apply cover
  intro i j k ij ik jk
  simp only [mem_internal,ij,ik,jk]
  tauto

variable {X Y : Finset V}

theorem Opt.max (h : Opt G X) (Y : Finset V) : #(outside G Y) ≤ #(outside G X) := by
  have := cut_size G X;have := cut_size G Y;have := h Y
  omega

theorem Opt.flip (h : Opt G X) (s : Simple G) (v : V) :
    q (internal G X) v ≤ q (outside G X) v := by
  let Y := univ.filter (fun i => (i ∈ X ↔ i ≠ v))
  let I := internal G X
  let O := outside G X
  have ss : internal G Y ⊆ (I \ hub I v) ∪ hub O v := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ab,p⟩ := mem_internal.mp he
      have := s.ne ab
      simp only [Y,mem_filter,mem_univ,true_and] at p
      simp only [I,O,mem_union,mem_sdiff,hub_iff,mem_internal,mem_outside,ab,true_and]
      grind only
  have k : #I ≤ #(I \ hub I v) + #(hub O v) := (h Y).trans
    ((card_le_card ss).trans (card_union_le _ _))
  have eq := card_sdiff_add_card_eq_card (hub_sub I v)
  rw [← hub_card,← hub_card]
  change #(hub I v) ≤ #(hub O v)
  omega


def LocalCut (G : Ed V) (X : Finset V) :=
  ∀ v, q (internal G X) v ≤ q (outside G X) v

def Sat (G : Ed V) (X : Finset V) :=
  univ.filter (fun v => q (outside G X) v < q (internal G X) v + 2)

def Stuck (G : Ed V) (X : Finset V) :=
  ∀ i j k, s(i,j) ∈ internal G X → s(i,k) ∈ outside G X → s(j,k) ∈ G → k ∈ Sat G X

theorem q_add (D F : Ed V) (v : V) :
    q (D \ F) v + q (D ∩ F) v = q D v := by
  have a : nb (D \ F) v = nb D v \ nb F v := by ext;simp
  have b : nb (D ∩ F) v = nb D v ∩ nb F v := by ext;simp
  rw [q,q,q,a,b,card_sdiff_add_card_inter]

theorem cut_step (h : LocalCut G X) (s : Simple G)
    (ij : s(x,y) ∈ internal G X) (ik : s(x,z) ∈ outside G X) (jk : s(y,z) ∈ G)
    (a : z ∉ Sat G X) :
    LocalCut (G \ triangleEdges x y z) X ∧
    #(internal G X) = #(internal (G \ triangleEdges x y z) X) + 1 := by
  let T := triangleEdges x y z
  let D := G \ T
  have ai := (mem_internal.mp ij).1
  have ak := (mem_outside.mp ik).1
  have t := (mem_internal.mp ij).2
  have u := (mem_outside.mp ik).2
  have ne := s.ne ai; have nk := s.ne ak; have nj := s.ne jk
  have eq : internal D X = (internal G X).erase s(x,y) := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [mem_internal,D,mem_sdiff,mem_erase,ne_eq,T,mem_triangleEdges,Sym2.eq_iff]
      grind (splits := 24) only
  have eo : outside D X = outside G X \ {s(x,z),s(y,z)} := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [mem_outside,D,mem_sdiff,T,mem_triangleEdges,mem_insert,mem_singleton,Sym2.eq_iff]
      grind only
  change LocalCut D X ∧ #(internal G X) = #(internal D X) + 1
  refine ⟨?_,by rw [eq,card_erase_add_one ij]⟩
  have r : internal D X = internal G X \ {s(x,y)} := by rw [eq,sdiff_singleton_eq_erase]
  intro v
  have b := h v
  have m := q_add (internal G X) {s(x,y)} v
  have n := q_add (outside G X) {s(x,z),s(y,z)} v
  rw [r,eo]
  by_cases vz : v = z
  · have l : q (internal G X) v + 2 ≤ q (outside G X) v := by
      subst v;simpa [Sat] using a
    have le : q (outside G X ∩ {s(x,z),s(y,z)}) v ≤ 2 :=
      (hub_card _ _).symm.le.trans ((card_le_card ((hub_sub _ _).trans inter_subset_right)).trans card_le_two)
    omega
  by_cases vv : v = x ∨ v = y
  · have one : 1 ≤ q (internal G X ∩ {s(x,y)}) v := by
      apply card_pos.mpr
      rcases vv with rfl|rfl
      · exact ⟨y,mem_nb.mpr (mem_inter.mpr ⟨ij,mem_singleton_self _⟩)⟩
      exact ⟨x,mem_nb.mpr (rev (mem_inter.mpr ⟨ij,mem_singleton_self _⟩))⟩
    have le : q (outside G X ∩ {s(x,z),s(y,z)}) v ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      simp only [mem_nb,mem_inter,mem_insert,mem_singleton,Sym2.eq_iff] at hi hj
      grind only
    omega
  have zero : q (outside G X ∩ {s(x,z),s(y,z)}) v = 0 := by
    rw [q,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro i hi
    simp only [mem_nb,mem_inter,mem_insert,mem_singleton,Sym2.eq_iff] at hi
    grind only
  omega

/-- Freeze an optimum cut, peeling only if the third vertex retains
at least as many crossing as internal edges. -/
theorem cut_peel (s : Simple G) (h : LocalCut G X) :
    ∃ H ⊆ G, ∃ r : ℕ, LocalCut H X ∧ Stuck H X ∧ #H+3*r = #G ∧
      pk H + r ≤ pk G ∧ #(internal G X) = #(internal H X) + r := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases p : Stuck G X
    · exact ⟨G,Subset.refl _,0,h,p,by omega,by omega,by omega⟩
    unfold Stuck at p;push Not at p
    obtain ⟨i,j,k,a,b,jk,l⟩ := p
    obtain ⟨step,sz⟩ := cut_step h s a b jk l
    obtain ⟨ij,t⟩ := mem_internal.mp a
    obtain ⟨ik,u⟩ := mem_outside.mp b
    let T := triangleEdges i j k
    have st : T ⊆ G := by simp [T,triangleEdges,insert_subset_iff,ij,ik,jk]
    have three : #T = 3 := triangleEdges_card (s.ne ij) (s.ne ik) (s.ne jk)
    have one : 1 ≤ pk T := tri_pk (s.mono st) (x := i) (y := j) (z := k)
      (by simp [T]) (by simp [T]) (by simp [T])
    let D := G \ T
    have eq : #D + #T = #G := card_sdiff_add_card_eq_card st
    have lt : D ⊂ G := ⟨sdiff_subset,fun m => (mem_sdiff.mp (m ij)).2 (by simp [T])⟩
    have le : pk T + pk D ≤ pk G := pk_add
      (disjoint_left.mpr fun _ q e => (mem_sdiff.mp e).2 q) st lt.1
    obtain ⟨H,r,n,hy,w,e,num,v⟩ := ih D lt (s.mono lt.1) step
    change #(internal G X) = #(internal D X) + 1 at sz
    exact ⟨H,r.trans lt.1,n+1,hy,w,by omega,by omega,by omega⟩

end
end TuzaFive
