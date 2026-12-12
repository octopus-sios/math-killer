import Conjectures.UniqueMaximumPlanar.Subrotation

/-!
# Tightening the five-colour problem on just the required faces

The rotations P,Q of the two ends of the incidences encode the variables
and constraints respectively. The other faces (not tested for a unique
maximum) have corners indexed by cycles of QP. Two distinct variables
on such a face can be identified unless there is a constraint using
both. This gives a direct contraction reduction without a properness
requirement on pairs of consecutive vertices of a long face.
-/

namespace UniqueMaximumPlanar.Closure.Rotation
noncomputable section
open Classical Fintype
variable {I : Type} [Fintype I]

abbrev blockOf (p : I → I) := cls id p

namespace Switch

variable {p r : I → I} {x y : I}

/-- In one old cycle, exchanging two successors splits the cycle.
The arc starting just after y and ending at x becomes closed. -/
lemma split (h : Switch p r x y) (hp : Function.Injective p)
    (hr : Function.Injective r) (ne : x ≠ y) (he : blockOf p x = blockOf p y) :
    cyc p + 1 = cyc r := by
  apply h.symmetry.merge hr
  have eq : lab id p y = lab id p x := Subtype.ext he.symm
  have hex := reach (asCycles p) hp eq
  let k := Nat.find hex
  have hk : p^[k] y = x := Nat.find_spec hex
  have pos : 0 < k := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at hk
    exact ne hk.symm
  let arc (i : I) := ∃ n : ℕ, n < k ∧ p^[n+1] y = i
  have yes : arc x := ⟨k-1,by omega,by rw [Nat.sub_add_cancel pos,hk]⟩
  have no : ¬ arc y := by
    rintro ⟨n,hn,hy⟩
    have e : p^[k-(n+1)] y = x := by
      rw [← hy,← Function.iterate_add_apply,Nat.sub_add_cancel hn]
      exact hk
    exact Nat.find_min hex (show k-(n+1) < k by omega) e
  have inv : Inv r arc := by
    apply forward hr
    intro i hi
    by_cases hx : i = x
    · exact ⟨0,pos,by rw [hx,h.left]; rfl⟩
    have hy : i ≠ y := fun e => no (e ▸ hi)
    obtain ⟨n,hn,hn'⟩ := hi
    have lt : n+1 < k := by
      by_contra! hn''
      rw [show n+1 = k by omega,hk] at hn'
      exact hx hn'.symm
    exact ⟨n+1,lt,by rw [Function.iterate_succ_apply',hn',h.rest i hx hy]⟩
  intro e
  exact no ((cls_iff.mp e arc (fun _ => Iff.rfl) inv).mp yes)

lemma merge_eq (h : Switch p r x y) (hp : Function.Injective p)
    (hr : Function.Injective r) (he : blockOf p x ≠ blockOf p y) :
    blockOf r x = blockOf r y := by
  by_contra e
  have := h.merge hp he
  have := h.symmetry.merge hr e
  omega

end Switch

/-- Spherical genus equation on the underlying bipartite graph. -/
def OnSphere (P Q : I → I) :=
  cyc P + cyc Q + cyc (Q ∘ P) = card I + 2 * parts P Q

/-- No variable appears twice in a constraint. -/
def Simple (P Q : I → I) :=
  ∀ i j, blockOf P i = blockOf P j → blockOf Q i = blockOf Q j → i = j

/-- Two variables occur together in some constraint. -/
def Meet (P Q : I → I) (x y : I) :=
  ∃ i j, blockOf P i = blockOf P x ∧ blockOf P j = blockOf P y ∧
    blockOf Q i = blockOf Q j

/-- Only Q-cycles, not the intervening faces, require a unique maximum. -/
def Soluble (P Q : I → I) :=
  ∃ c : I → Fin 5, (∀ i, c (P i) = c i) ∧
    ∀ i, ∃ j, blockOf Q j = blockOf Q i ∧
      ∀ k, blockOf Q k = blockOf Q i → k ≠ j → c k < c j

def Tight (P Q : I → I) :=
  ∀ x y, blockOf (Q ∘ P) x = blockOf (Q ∘ P) y → Meet P Q x y

lemma shift (P Q : Equiv.Perm I) : cyc (Q ∘ P) = cyc (P ∘ Q) := by
  have hc := asCycles (P ∘ Q)
  have he : Cycles (Q ∘ P) (lab id (P ∘ Q) ∘ P) := by
    constructor
    · exact hc.onto.comp P.surjective
    · exact fun i => hc.same (P i)
    · intro s hs i j he hi
      have h : Inv (P ∘ Q) (s ∘ P.symm) := by
        intro z
        simpa using hs (P.symm z)
      have := hc.single _ h (P i) (P j) he
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this hi
  exact cycles_num he

variable {P Q R : Equiv.Perm I} {x y : I}

lemma contraction (h : Switch P R x y) (he : blockOf (Q ∘ P) x = blockOf (Q ∘ P) y)
    (hne : ¬ Meet P Q x y) (hs : OnSphere P Q) (hi : Simple P Q) (hn : ¬ Soluble P Q) :
    OnSphere R Q ∧ Simple R Q ∧ ¬ Soluble R Q ∧ cyc R < cyc P := by
  have diff : blockOf P x ≠ blockOf P y := fun e => hne ⟨x,x,rfl,e,rfl⟩
  have same := h.merge_eq P.injective R.injective diff
  have nm := h.merge P.injective diff
  have back (s) (a : Inv R s) : Inv P s :=
    h.symmetry.inv a (cls_iff.mp same s (fun _ => Iff.rfl) a)
  have en : parts R Q = parts P Q := by
    apply num_eq
    intro i j
    rw [cls_iff,cls_iff]
    refine ⟨fun e s a b => e s (back s a) b,fun e s a b => e s (h.inv a ?_) b⟩
    exact cls_iff.mp he s (fun _ => Iff.rfl) (fun k => (b _).trans (a k))
  refine ⟨?_,?_,?_,by omega⟩
  · have nf := (h.post Q).split (Q.injective.comp P.injective)
      (Q.injective.comp R.injective) (fun e => diff (congrArg (blockOf P) e)) he
    unfold OnSphere at hs ⊢
    omega
  · intro i j hij eq
    apply hi i j _ eq
    let m i := glue (blockOf P x) (blockOf P y) (blockOf P i)
    have hm : m i = m j := by
      let s k := m i = m k
      have a : Inv P s := fun k => by simp only [s,m,blockOf,cr]
      have e : s x ↔ s y := by simp [s,m,glue,Ne.symm diff]
      exact (cls_iff.mp hij s (fun _ => Iff.rfl) (h.inv a e)).mp rfl
    unfold m glue at hm
    split at hm <;> split at hm
    · exact Eq.trans (show blockOf P i = blockOf P x by assumption)
        (Eq.symm (show blockOf P j = blockOf P x by assumption))
    · exact (hne ⟨i,j,by assumption,hm.symm,eq⟩).elim
    · exact (hne ⟨j,i,by assumption,hm,eq.symm⟩).elim
    · exact hm
  · rintro ⟨c,hc,hw⟩
    apply hn
    refine ⟨c,fun i => ?_,hw⟩
    exact (back (fun j => c j = c i) (fun k => by simp only [hc]) i).mpr rfl

theorem tighten (hs : OnSphere P Q) (hi : Simple P Q) (hn : ¬ Soluble P Q) :
    ∃ R : Equiv.Perm I, OnSphere R Q ∧ Simple R Q ∧ Tight R Q ∧ ¬ Soluble R Q := by
  generalize ek : cyc P = k
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases ht : Tight P Q
    · exact ⟨P,hs,hi,ht,hn⟩
    unfold Tight at ht
    push Not at ht
    obtain ⟨x,y,he,hne⟩ := ht
    let R := (Equiv.swap x y).trans P
    have sw : Switch P R x y := by
      constructor
      · simp [R]
      · simp [R]
      · intro i a b
        simp [R,Equiv.swap_apply_of_ne_of_ne a b]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := contraction sw he hne hs hi hn
    exact ih _ (by omega : cyc R < k) h₁ h₂ h₃ rfl

lemma block_iff {p : I → I} {A : Type} {l : I → A} (h : Cycles p l) {i j : I} :
    blockOf p i = blockOf p j ↔ l i = l j := by
  constructor
  · intro he
    exact (cls_iff.mp he (fun k => l i = l k) (fun _ => Iff.rfl)
      (fun _ => by simp only [h.same])).mp rfl
  · intro e
    exact h.single (fun k => blockOf p i = blockOf p k) (fun _ => by simp only [blockOf,cr]) i j e rfl

lemma descends {A B : Type} {a : I → A} {b : I → B} (hl : Cycles P a) (hr : Cycles Q b)
    (hc : Soluble P Q) : ∃ f : A → Fin 5, ∀ w, Wins f {x | ∃ i, b i = w ∧ a i = x} := by
  obtain ⟨c,hc,hw⟩ := hc
  let f x := c (hl.onto x).choose
  have eq (i) : f (a i) = c i :=
    hl.single (fun j => c j = c i) (fun _ => by simp only [hc]) i _
      (hl.onto (a i)).choose_spec.symm rfl
  refine ⟨f,fun w _ => ?_⟩
  obtain ⟨i,rfl⟩ := hr.onto w
  obtain ⟨j,hj,hmax⟩ := hw i
  refine ⟨a j,⟨j,(block_iff hr).mp hj,rfl⟩,?_⟩
  rintro _ ⟨k,hk,rfl⟩ ne
  rw [eq,eq]
  exact hmax k ((block_iff hr).mpr hk) (fun e => ne (congrArg a e))

/-- A direct alternative obstruction on incidences only. In each
intervening face, every two variables must already occur together
somewhere. The five-colour condition still tests only the mandatory
faces. -/
theorem tight_obstruction {n : ℕ} (G : SimpleGraph (Fin n)) (hp : Planar G)
    (hi : ∀ x, ∃ y, G.Adj x y) (hn : ¬ HasUM G 7) :
    ∃ (J : Type) (_ : Fintype J) (L R : Equiv.Perm J),
      OnSphere L R ∧ Simple L R ∧ Tight L R ∧ ¬ Soluble L R := by
  have many : 1 < n := by
    by_contra! h
    apply hn
    refine ⟨fun _ => 0, fun x => ?_⟩
    obtain ⟨y,hy⟩ := hi x
    exact (hy.ne (Fin.ext (by omega))).elim
  obtain ⟨H,U,W,_,hp',hb,hs,_,ha,_,hc⟩ := obstruction G hp hi hn
  have left (x : U) : ∃ y : W, H.Adj x.val y.val := by
    obtain ⟨g,hg⟩ := ha x x.property
    exact ⟨⟨g 0,(hg 0).1⟩,(hg 0).2.symm⟩
  have right (y : W) : ∃ x : U, H.Adj x.val y.val := by
    obtain ⟨x,hx⟩ := (hs y y.property).nonempty
    exact ⟨⟨x,hb.symm.mem_of_mem_adj y.property hx⟩,SimpleGraph.Adj.symm hx⟩
  obtain ⟨L,R,hl,hr,he⟩ := subrotation H many hp' hb.1 left right
  have sph : OnSphere L R := by
    rw [OnSphere,cycles_num hl,cycles_num hr,shift]
    exact he
  have sim : Simple L R := by
    intro i j h h'
    exact Subtype.ext (Prod.ext ((block_iff hl).mp h) ((block_iff hr).mp h'))
  have bad : ¬ Soluble L R := by
    intro c
    obtain ⟨f,hf⟩ := descends hl hr c
    let g (x : Fin n) : Fin 5 := if h : x ∈ U then f ⟨x,h⟩ else 0
    have eq (x : U) : g x = f x := by simp [g,x.property]
    apply hc
    refine ⟨g,fun w hw _ => ?_⟩
    let y : W := ⟨w,hw⟩
    obtain ⟨z,hz⟩ := right y
    obtain ⟨x,⟨i,hiy,hix⟩,hmax⟩ := hf y ⟨z,⟨(z,y),hz⟩,rfl,rfl⟩
    have hx : H.Adj x.val y.val := by rw [← hix,← hiy]; exact i.property
    refine ⟨x,hx.symm,fun u hu ne => ?_⟩
    let t : U := ⟨u,hb.symm.mem_of_mem_adj hw hu⟩
    change g t < g x
    rw [eq,eq]
    exact hmax t ⟨⟨(t,y),SimpleGraph.Adj.symm hu⟩,rfl,rfl⟩ (fun e => ne (congrArg Subtype.val e))
  obtain ⟨L',h'⟩ := tighten sph sim bad
  exact ⟨_,_,L',R,h'⟩

end
end UniqueMaximumPlanar.Closure.Rotation
