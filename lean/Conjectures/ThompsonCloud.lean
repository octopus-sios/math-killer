import Conjectures.ThompsonTriangle

/-! Restrictions of eigenspaces to coordinate classes. Frobenius translates
are constant on the same classes; together they supply a dimension lower bound. -/
namespace ThompsonCyclicMatrix.Binary
open Matrix Module LinearMap Equiv Finset
noncomputable section
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {z : K}

open scoped Classical

def N (A : Matrix ι ι K) (z : K) (i : ι) := univ.filter (cuts A z i)

def flat (K : Type*) [Field K] (s : Finset ι) : Submodule K (ι → K) where
  carrier := {x | ∀ i ∉ s, ∀ j ∉ s, x i = x j}
  add_mem' := fun hx hy i hi j hj => congrArg₂ (· + ·) (hx i hi j hj) (hy i hi j hj)
  smul_mem' := fun c _ hx i hi j hj => congrArg (c • ·) (hx i hi j hj)
  zero_mem' := fun _ _ _ _ => rfl

variable {i j : ι}

omit [DecidableEq ι] in
lemma flat_le {s : Finset ι} (hi : i ∉ s) : finrank K (flat K s) ≤ #s + 1 := by
  let L : flat K s →ₗ[K] (↥s → K) × K :=
    { toFun := fun x => (fun a => x.val a.val, x.val i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective L := by
    intro x y he
    apply Subtype.ext; ext j
    by_cases hj : j ∈ s
    · exact congrFun (congrArg Prod.fst he) ⟨j,hj⟩
    · exact (x.property _ hj _ hi).trans ((congrArg Prod.snd he).trans (y.property _ hi _ hj))
  simpa only [finrank_prod, finrank_pi, Fintype.card_coe, finrank_self]
    using finrank_le_finrank_of_injective inj

omit [DecidableEq ι] in
lemma mN : j ∈ N A z i ↔ cuts A z i j := by simp [N]

omit [DecidableEq ι] in
lemma nN : i ∉ N A z i := by
  rw [mN]; rintro ⟨_,_,e⟩; exact e rfl

omit [DecidableEq ι] in
lemma nocut (h : ¬cuts A z i j) {x} (hx : x ∈ E A z) : x i = x j :=
  by_contra fun ne => h ⟨_,hx,ne⟩

omit [DecidableEq ι] in
lemma flat_bundle {S : Finset K} (h : ∀ w ∈ S, ∀ j, ¬cuts A z i j → ¬cuts A w i j) :
    bundle A S ≤ flat K (N A z i) := by
  apply Finset.sup_le
  intro w hw x hx j hj k hk
  exact (nocut (h _ hw j (mt mN.mpr hj)) hx).symm.trans (nocut (h _ hw k (mt mN.mpr hk)) hx)

omit [DecidableEq ι] in
lemma flat_orth {S : Finset K} (h : 1 ∉ S) {x y : ι → K}
    (hx : x ∈ E A 1) (hy : y ∈ bundle Aᵀ S) : y ⬝ᵥ x = 0 := by
  let T : Submodule K (ι → K) :=
    { carrier := {v | v ⬝ᵥ x = 0}
      zero_mem' := zero_dotProduct _
      add_mem' := fun {a b} ha hb => by
        change a ⬝ᵥ x = 0 at ha; change b ⬝ᵥ x = 0 at hb
        change (a+b) ⬝ᵥ x = 0; rw [add_dotProduct, ha, hb, zero_add]
      smul_mem' := fun c a ha => by
        change a ⬝ᵥ x = 0 at ha; change (c • a) ⬝ᵥ x = 0
        rw [smul_dotProduct, ha, smul_zero] }
  have he : bundle Aᵀ S ≤ T := Finset.sup_le fun w hw _ hv =>
    orth hx hv (fun e => h (e.symm ▸ hw))
  exact he hy

lemma singleton_orth {S : Finset K} {s : Finset ι} (h : 1 ∉ S)
    (he : bundle Aᵀ S = flat K s) {x : ι → K} (hx : x ∈ E A 1) (hi : i ∈ s) : x i = 0 := by
  have hm : Pi.single i (1 : K) ∈ bundle Aᵀ S := by
    rw [he]; intro a ha b hb
    have ea : a ≠ i := fun e => ha (e.symm ▸ hi)
    have eb : b ≠ i := fun e => hb (e.symm ▸ hi)
    simp [ea,eb]
  simpa only [single_dotProduct, one_mul] using flat_orth h hx hm

variable [CharP K 2] [IsAlgClosed K]

omit [DecidableEq ι] in
lemma pair_dim (ha : bin A) (hz : z^2 ≠ z) (hd : 1 < d A z) (i : ι) :
    4 ≤ finrank K (bundle A {z^2,z}) ∧ bundle A {z^2,z} ≤ flat K (N A z i) ∧
    3 ≤ #(N A z i) := by
  have h : 4 ≤ finrank K (bundle A {z^2,z}) := by
    rw [dim_bundle, sum_pair hz]; have := ha.sq z hd; omega
  have g : bundle A {z^2,z} ≤ flat K (N A z i) := by
    apply flat_bundle
    intro w hw a e
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ha.cuts_sq e
    · exact e
  exact ⟨h,g,by have := h.trans ((Submodule.finrank_mono g).trans (flat_le nN)); omega⟩

omit [IsAlgClosed K] in
lemma nzsq (hz : z^2 ≠ z) : 1 ∉ ({z^2,z} : Finset K) := by
  have g : z ≠ 1 := fun e => hz (by simp [e])
  have t : z^2 ≠ 1 := fun e => g ((_root_.frobenius K 2).injective
    (e.trans (map_one (_root_.frobenius K 2)).symm))
  simp [Ne.symm t, Ne.symm g]

/-- A cover by one row and one column, with the smaller arm on the left. -/
lemma short_arm (hn : Fintype.card ι ≤ 7) (ha : bin A) (hz : z^2 ≠ z)
    (hd : 1 < d A z) (ho : 0 < d A 1) (hb : ¬Better A z) (e : edge A z i j)
    (dis : Disjoint (N A z i) (N Aᵀ z j)) (hs : #(N Aᵀ z j) ≤ 3) : False := by
  obtain ⟨h,g,h3⟩ := pair_dim ha.tr hz (by rwa [dt]) j
  have ht := flat_le (K := K) (nN (i := j) (A := Aᵀ) (z := z))
  have eq := Submodule.eq_of_le_of_finrank_le g (by omega)
  obtain ⟨x,hx,nx⟩ := witness ho
  have hh : x i = 0 := singleton_orth (nzsq hz) eq hx (mN.mpr e.2.rev)
  have he : ∀ a ∈ N A z i ∪ N Aᵀ z j, x a = 0 := by
    intro a hmem
    rcases mem_union.mp hmem with l|r
    · have hna := disjoint_left.mp dis l
      have c : cuts Aᵀ z i a := by
        obtain ⟨v,hv,hv'⟩ := e.2
        exact ⟨v,hv,by rw [← nocut (mt mN.mpr hna) hv]; exact hv'⟩
      exact ((stuck (by intro h0; apply hz; simp [h0]) hb ⟨mN.mp l,c⟩).fixed hx).symm.trans hh
    · exact singleton_orth (nzsq hz) eq hx r
  have hc : #((N A z i ∪ N Aᵀ z j)ᶜ : Finset ι) ≤ 1 := by
    rw [card_compl, card_union_of_disjoint dis]
    have := (pair_dim ha hz hd i).2.2; omega
  have hm : (fun _ : ι => (1 : K)) ∈ bundle Aᵀ {z^2,z} := by
    rw [eq]; intro _ _ _ _; rfl
  have hsum : ∑ a, x a = 0 := by simpa [dotProduct] using flat_orth (nzsq hz) hx hm
  apply nx
  ext a
  by_cases hu : a ∈ N A z i ∪ N Aᵀ z j
  · exact he a hu
  rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ hba => he b (by
    by_contra hu'
    exact hba (card_le_one.mp hc b (mem_compl.mpr hu') a (mem_compl.mpr hu))))] at hsum
  exact hsum

omit [DecidableEq ι] [IsAlgClosed K] in
lemma off (ha : bin A) (hz : z^2 ≠ z) (hd : 1 < d A z) (i j : ι) :
    ∃ x ∈ E A z, x i = x j ∧ ∃ k, x i ≠ x k := by
  by_contra! h
  apply hd.not_ge
  apply le_one ((LinearMap.proj i : (ι → K) →ₗ[K] K) - LinearMap.proj j)
  intro x hx e
  have he := h _ hx (sub_eq_zero.mp e)
  have heq : z * x i = (∑ j, A i j) * x i := by
    rw [Finset.sum_mul]
    change (z • x) i = _
    rw [← mem.mp hx]
    exact Finset.sum_congr rfl fun j _ => congrArg (A i j * ·) (he j).symm
  have hi : x i = 0 := by
    by_contra hn
    have r := mul_right_cancel₀ hn heq
    apply hz
    rw [r]
    change (_root_.frobenius K 2) (∑ j, A i j) = _
    rw [map_sum]; exact sum_congr rfl fun j _ => ha i j
  exact funext fun a => (he a).symm.trans hi

omit [DecidableEq ι] [CharP K 2] [IsAlgClosed K] in
lemma transport {k : ι} (h : ¬cuts A z i j) (g : cuts A z i k) : cuts A z j k := by
  obtain ⟨x,hx,e⟩ := g; exact ⟨x,hx,by rw [← nocut h hx]; exact e⟩

omit [IsAlgClosed K] in
/-- Two points coinciding in the left cloud force a row-column cover if
there is no improving move. -/
private lemma corner (ha : bin A) (hz : z^2 ≠ z) (hd : 1 < d A z)
    (hb : ¬Better A z) (e : edge A z i j) {k : ι}
    (hk : ¬cuts Aᵀ z i k) (ki : cuts A z i k) (kj : cuts A z j k) :
    Disjoint (N A z j) (N Aᵀ z i) := by
  have nz : z ≠ 0 := fun h => hz (by simp [h])
  obtain ⟨x,hx,xj,l,xl⟩ := off ha.tr hz (by rwa [dt]) i j
  have xk := nocut hk hx
  have ek : edge A z k j := ⟨kj.rev,transport hk e.2⟩
  have row (a : ι) (hne : x i ≠ x a) : ¬cuts A z j a := by
    intro c
    have ja : edge A z j a := ⟨c,x,hx,xj ▸ hne⟩
    have ia : ¬cuts A z i a := fun g => hb (triangle nz e ⟨g,x,hx,hne⟩ ja
      (test_of e hx xj hne))
    have ka : edge A z k a := ⟨(transport ia ki).rev,x,hx,xk ▸ hne⟩
    exact hb (triangle nz ek ka ja (test_of ek hx (xk.symm.trans xj) (xk ▸ hne)))
  apply disjoint_left.mpr
  intro t ht ht'
  have jt := mN.mp ht
  have it := mN.mp ht'
  have xt : x i = x t := by_contra fun h => row t h jt
  have jl := row l xl
  have tl : edge A z t l := ⟨(transport jl jt).rev,x,hx,xt ▸ xl⟩
  have il : edge A z i l := ⟨(transport jl e.rev.1).rev,x,hx,xl⟩
  have kl : edge A z k l := ⟨(transport jl kj).rev,x,hx,xk ▸ xl⟩
  have hh : ¬cuts A z i t := fun g =>
    hb (triangle nz ⟨g,it⟩ il tl (test_of ⟨g,it⟩ hx xt xl))
  have kt : edge A z k t := ⟨(transport hh ki).rev,transport hk it⟩
  exact hb (triangle nz kt kl tl (test_of kt hx (xk.symm.trans xt) (xk ▸ xl)))

lemma improve (hn : Fintype.card ι ≤ 7) (ha : bin A) (hz : z^2 ≠ z)
    (hd : 1 < d A z) (ho : 0 < d A 1) : Better A z := by
  by_contra hb
  have aux {a b : ι} (e : edge A z a b)
      (dis : Disjoint (N A z b) (N Aᵀ z a)) : False := by
    have h := card_le_univ (N A z b ∪ N Aᵀ z a)
    rw [card_union_of_disjoint dis] at h
    by_cases h3 : #(N Aᵀ z a) ≤ 3
    · exact short_arm hn ha hz hd ho hb e.rev dis h3
    exact short_arm hn ha.tr hz (by rwa [dt]) (by rwa [dt]) (fun h => hb h.tr) e.tr
      (by rw [transpose_transpose]; exact dis.symm) (by rw [transpose_transpose]; omega)
  obtain ⟨a,b,e⟩ := edge_exists hd
  obtain ⟨y,hy,yb,k,yk⟩ := off ha hz hd a b
  have ak : cuts A z a k := ⟨y,hy,yk⟩
  have bk : cuts A z b k := ⟨y,hy,yb ▸ yk⟩
  by_cases u : cuts Aᵀ z a k
  · by_cases v : cuts Aᵀ z b k
    · apply hb
      apply Better.tr
      have hy' : y ∈ E Aᵀᵀ z := by rw [transpose_transpose]; exact hy
      exact triangle (by intro h; apply hz; simp [h]) e.tr (edge.tr ⟨ak,u⟩) (edge.tr ⟨bk,v⟩)
        (test_of e.tr hy' yb yk)
    · exact aux e.rev (corner ha hz hd hb e.rev v bk ak)
  · exact aux e (corner ha hz hd hb e u ak bk)

end
end ThompsonCyclicMatrix.Binary
