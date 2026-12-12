import Conjectures.YiboGaoWeylConvexBalance.Blockers

/-! # The exposed four-braid obstruction in B

A fourth letter would complete the braid even if there are irrelevant
letters between its positions. Only the middle intervening segment
needs to commute with both labels.
-/

namespace YiboGaoWeylConvexBalance.Peaks
open CoxeterSystem Cuts

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "π " => cs.wordProd
local prefix:100 "σ " => cs.simple
variable {a : List B}

def seg (a : List B) (x y : Fin a.length) :=
  (a.drop (x.val+1)).take (y.val-(x.val+1))

lemma join_seg {x y : Fin a.length} (lt : x < y) :
    seg a x y ++ a.get y :: a.drop (y.val+1) = a.drop (x.val+1) := by
  have hd : (a.drop (x.val+1)).drop (y.val-(x.val+1)) = a.drop y.val := by
    rw [List.drop_drop,Nat.add_sub_of_le lt]
  rw [List.get_eq_getElem,List.getElem_cons_drop,← hd,seg,List.take_append_drop]

lemma in_seg {x y : Fin a.length} {j : B}
    (h : j ∈ seg a x y) : ∃ z, x < z ∧ z < y ∧ a.get z = j := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  simp only [seg,List.length_take,List.length_drop] at hi
  simp only [seg,List.getElem_take,List.getElem_drop] at e
  exact ⟨⟨x.val+1+i,by omega⟩,by change x.val < x.val+1+i; omega,
    by change x.val+1+i < y.val; omega,e⟩

lemma between_equal (ra : cs.IsReduced a) {x y : Fin a.length}
    (lt : x < y) (eq : a.get x = a.get y) :
    ∃ z, x < z ∧ z < y ∧ M (a.get x) (a.get z) ≠ 2 := by
  by_contra no
  apply no_repeat cs ra (a.take x.val) (seg a x y) (a.drop (y.val+1)) (a.get x)
  · rw [eq,join_seg lt,← eq,List.get_eq_getElem,List.getElem_cons_drop,List.take_append_drop]
  · intro j hj
    obtain ⟨z,l,r,rfl⟩ := in_seg hj
    exact Classical.byContradiction fun h => no ⟨z,l,r,h⟩

private lemma comm {i : B} (l : List B) (h : ∀ j ∈ l, M i j = 2) :
    σ i * π l = π l * σ i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [wordProd_cons,← mul_assoc,commute_simple cs (h j (by simp)),mul_assoc,
      ih (fun k hk => h k (by simp [hk])),mul_assoc]

private lemma proj_invar [DecidableEq B] {i j : B} (h : M i j = 4) {b : List B}
    (m : Commutations M a b) :
    a.filter (fun k => k == i || k == j) = b.filter (fun k => k == i || k == j) := by
  induction m with
  | refl => rfl
  | trans _ _ ih jh => exact ih.trans jh
  | cons _ _ ih => simp only [List.filter_cons,ih]
  | swap x y a e =>
    have yx := (M.symmetric y x).trans e
    simp only [List.filter_cons,Bool.or_eq_true,beq_iff_eq]
    split_ifs <;> first | rfl | grind [CoxeterMatrix.diagonal]

lemma no_four (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a))
    {x y z t : Fin a.length} (xy : x < y) (yz : y < z) (zt : z < t)
    (xz : a.get x = a.get z) (yt : a.get y = a.get t)
    (m : M (a.get x) (a.get y) = 4)
    (first : ∀ w, x < w → w < y → M (a.get x) (a.get w) = 2)
    (mid : ∀ w, y < w → w < z → M (a.get x) (a.get w) = 2 ∧ M (a.get y) (a.get w) = 2)
    (last : ∀ w, z < w → w < t → M (a.get y) (a.get w) = 2) : False := by
  classical
  let i := a.get x
  let j := a.get y
  let A := seg a x y
  let D := seg a y z
  let C := seg a z t
  let l := a.take x.val
  let r := a.drop (t.val+1)
  have old : a = l ++ i :: (A ++ j :: (D ++ i :: (C ++ j :: r))) := by
    have e : a = l ++ i :: (A ++ j :: (D ++ a.get z :: (C ++ a.get t :: r))) := by
      unfold l i A j D C r
      rw [join_seg zt,join_seg yz,join_seg xy,List.get_eq_getElem,List.getElem_cons_drop,
        List.take_append_drop]
    nth_rw 1 [← xz,← yt] at e
    exact e
  have ca (k) (hk : k ∈ A) : M i k = 2 := by
    obtain ⟨w,a,b,rfl⟩ := in_seg hk; exact first w a b
  have cd (k) (hk : k ∈ D) : M i k = 2 ∧ M j k = 2 := by
    obtain ⟨w,a,b,rfl⟩ := in_seg hk; exact mid w a b
  have cc (k) (hk : k ∈ C) : M j k = 2 := by
    obtain ⟨w,a,b,rfl⟩ := in_seg hk; exact last w a b
  let b := l ++ (A ++ (D ++ j :: i :: j :: i :: (C ++ r)))
  have braid : σ i * (σ j * (σ i * σ j)) = σ j * (σ i * (σ j * σ i)) := by
    have e := cs.wordProd_braidWord_eq i j
    have eq : M i j = 4 := m
    unfold braidWord at e
    rw [M.symmetric j i,eq] at e
    change π [i,j,i,j] = π [j,i,j,i] at e
    simpa [wordProd_cons] using e
  have pb : π b = π a := by
    conv_rhs => rw [old]
    simp only [b,wordProd_append,wordProd_cons]
    rw [← mul_assoc (σ i) (π A),comm cs A ca,
      ← mul_assoc (σ j) (π D),comm cs D (fun k h => (cd k h).2),
      ← mul_assoc (π C) (σ j),← comm cs C cc]
    simp only [mul_assoc]
    rw [← mul_assoc (σ i) (π D),comm cs D (fun k h => (cd k h).1),mul_assoc (π D)]
    have eq (w : W) : σ i * (σ j * (σ i * (σ j*w))) = σ j * (σ i * (σ j * (σ i*w))) := by
      simpa only [mul_assoc] using congrArg (· * w) braid
    rw [eq]
  have rb : cs.IsReduced b := by
    rw [CoxeterSystem.IsReduced,pb,ra.eq]
    conv_lhs => rw [old]
    simp only [b,List.length_append,List.length_cons]; omega
  have m' : M i j = 4 := m
  have v := proj_invar m' (fc a b ra rb rfl pb)
  let P (k : B) := k == i || k == j
  have ne : i ≠ j := by intro eq; rw [eq,M.diagonal] at m'; contradiction
  have none (u : List B) (ok : (∀ k ∈ u, M i k = 2) ∨ (∀ k ∈ u, M j k = 2)) :
      u.filter P = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have := M.symmetric j i
    simp [P]
    rcases ok with h|h <;> have := h _ hk <;> grind [CoxeterMatrix.diagonal]
  change a.filter P = b.filter P at v
  have pi : P i := by simp [P]
  have pj : P j := by simp [P]
  have fa := none A (.inl ca)
  have fd := none D (.inl fun k h => (cd k h).1)
  have fc' := none C (.inr cc)
  conv_lhs at v => rw [old]
  simp [b,fa,fd,fc',pi,pj,ne] at v

end YiboGaoWeylConvexBalance.Peaks
