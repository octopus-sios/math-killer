import Conjectures.YiboGaoWeylConvexBalance.Inversions

/-!
# Commutation classes and cuts of a reduced expression

Tag each position by its right inversion. A legal commutation swaps
the tagged letters, so the property "no chosen letter precedes an
unchosen dependent one" is invariant. Conversely we can move exactly
the chosen letters to the right, preserving their reflection tags.
-/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

local prefix:100 "ρ " => cs.rightInvSeq

/-- Only exchanges of adjacent letters with Coxeter exponent two.
`cons` allows the exchange under any prefix. -/
inductive Commutations (M : CoxeterMatrix B) : List B → List B → Prop where
  | refl (a : List B) : Commutations M a a
  | swap (i j : B) (a : List B) (h : M i j = 2) :
      Commutations M (i::j::a) (j::i::a)
  | cons (i : B) {a b} : Commutations M a b → Commutations M (i::a) (i::b)
  | trans {a b c} : Commutations M a b → Commutations M b c → Commutations M a c

/-- Definition by a single commutation class (not by a heap criterion). -/
def FullyCommutative (w : W) : Prop :=
  ∀ a b, cs.IsReduced a → cs.IsReduced b → π a = w → π b = w → Commutations M a b

def tagged (a : List B) := a.zip (ρ a)

def Selected (P : W → Prop) (a : List B) : Prop :=
  (tagged cs a).Pairwise fun x y => P x.2 → M x.1 y.1 ≠ 2 → P y.2

private lemma tag_mem {a : List B} {x : B × W} (h : x ∈ tagged cs a) : x.2 ∈ ρ a := by
  have hm := List.mem_map_of_mem (f := Prod.snd) h
  rwa [tagged,List.map_snd_zip (by simp)] at hm

private lemma tag_cons (i : B) (a : List B) :
    tagged cs (i::a) = (i,(π a)⁻¹ * s i * π a) :: tagged cs a := rfl

private lemma tag_swap (i j : B) (a : List B) (h : M i j = 2) :
    tagged cs (i::j::a) =
      (i,(π a)⁻¹ * s i * π a) :: (j,(π a)⁻¹ * s j * π a) :: tagged cs a := by
  rw [tag_cons,tag_cons,wordProd_cons,mul_inv_rev,cs.inv_simple]
  rw [mul_assoc, mul_assoc, ← mul_assoc (s i), commute_simple cs h, mul_assoc (s j) (s i),
    simple_mul_simple_cancel_left, mul_assoc, mul_assoc]

theorem selected_invariant {a b : List B} (h : Commutations M a b) (P : W → Prop) :
    π a = π b ∧ (tagged cs a).Perm (tagged cs b) ∧ (Selected cs P a ↔ Selected cs P b) := by
  induction h with
  | refl => exact ⟨rfl,.refl _,Iff.rfl⟩
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1, ih.2.1.trans jh.2.1, ih.2.2.trans jh.2.2⟩
  | cons i _ ih =>
    refine ⟨by rw [wordProd_cons,wordProd_cons,ih.1], ?_, ?_⟩
    · rw [tag_cons, tag_cons, ih.1]; exact .cons _ ih.2.1
    · unfold Selected at *
      simp only [tag_cons,List.pairwise_cons,ih.1,ih.2.1.mem_iff,ih.2.2]
  | swap i j a hij =>
    have hji := (M.symmetric j i).trans hij
    refine ⟨by rw [wordProd_cons,wordProd_cons,wordProd_cons,wordProd_cons,
      ← mul_assoc, commute_simple cs hij,mul_assoc], ?_, ?_⟩
    · rw [tag_swap cs i j a hij,tag_swap cs j i a hji]; exact .swap ..
    · simp only [Selected, tag_swap cs i j a hij,tag_swap cs j i a hji,
        List.pairwise_cons,List.mem_cons]
      grind

private lemma commute_prod {i : B} (c : List B) (h : ∀ j ∈ c, M i j = 2) :
    s i * π c = π c * s i := by
  induction c with
  | nil => simp
  | cons j c ih =>
    rw [wordProd_cons,← mul_assoc,commute_simple cs (h j (by simp)),mul_assoc,
      ih (fun k hk => h k (by simp [hk])),mul_assoc]

theorem split_selected {P : W → Prop} {a : List B} (h : Selected cs P a) :
    ∃ c d : List B, π a = π c * π d ∧ a.length = c.length + d.length ∧
      (∀ t, t ∈ ρ d ↔ t ∈ ρ a ∧ P t) ∧
      ∀ j ∈ c, ∃ t, (j,t) ∈ tagged cs a ∧ ¬ P t := by
  induction a with
  | nil => exact ⟨[],[],by simp, rfl, by simp,by simp⟩
  | cons i a ih =>
    let u := (π a)⁻¹ * s i * π a
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    obtain ⟨c,d,hprod,hlen,mem,other⟩ := ih tail
    by_cases pu : P u
    · have comm : s i * π c = π c * s i := by
        apply commute_prod
        intro j hj
        obtain ⟨t,mt,nt⟩ := other j hj
        by_contra ne
        exact nt (head (j,t) mt pu ne)
      refine ⟨c,i::d,?_,by simp [hlen,Nat.add_assoc],?_,?_⟩
      · rw [wordProd_cons,wordProd_cons,hprod,← mul_assoc,comm,mul_assoc]
      · have eu : u = (π d)⁻¹ * s i * π d := by
          unfold u
          rw [hprod,mul_inv_rev,mul_assoc,mul_assoc,← mul_assoc (s i),comm]
          group
        intro t
        change t ∈ ((π d)⁻¹ * s i * π d :: ρ d) ↔ t ∈ (u :: ρ a) ∧ _
        rw [← eu,List.mem_cons,List.mem_cons,mem]
        grind
      · intro j hj
        obtain ⟨t,mt,nt⟩ := other j hj
        exact ⟨t,List.mem_cons_of_mem _ mt,nt⟩
    · refine ⟨i::c,d,?_,by simp [hlen,Nat.add_right_comm],?_,?_⟩
      · rw [wordProd_cons,wordProd_cons,hprod,mul_assoc]
      · intro t
        change t ∈ ρ d ↔ t ∈ (u :: ρ a) ∧ _
        rw [List.mem_cons,mem]; grind
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact ⟨u,.head _,pu⟩
        obtain ⟨t,mt,nt⟩ := other j hj
        exact ⟨t,List.mem_cons_of_mem _ mt,nt⟩

/-- The left weak interval from the identity. -/
def Below (w v : W) := ℓ (w*v⁻¹) + ℓ v = ℓ w

theorem suffix_witness {w v : W} (h : Below cs w v) :
    ∃ c d : List B, cs.IsReduced (c++d) ∧ π (c++d) = w ∧ cs.IsReduced d ∧ π d = v := by
  obtain ⟨c,hc,ec⟩ := cs.exists_isReduced (w*v⁻¹)
  obtain ⟨d,hd,ed⟩ := cs.exists_isReduced v
  have ep : π (c++d) = w := by rw [wordProd_append,← ed,← ec]; simp
  refine ⟨c,d,?_,ep,hd,ed.symm⟩
  rw [CoxeterSystem.IsReduced,ep,List.length_append,← hc.eq,← hd.eq,← ec,← ed]
  exact h.symm

private lemma suffix_contains (c d : List B) (t : W) (h : t ∈ ρ d) : t ∈ ρ (c++d) := by
  induction c with
  | nil => exact h
  | cons i c ih => exact List.mem_cons_of_mem _ ih

theorem below_inversions {w v : W} (h : Below cs w v) {t : W}
    (ht : cs.IsRightInversion v t) : cs.IsRightInversion w t := by
  obtain ⟨c,d,hc,ec,hd,ed⟩ := suffix_witness cs h
  rw [← ed,← rightInvSeq_iff cs hd] at ht
  rw [← ec,← rightInvSeq_iff cs hc]
  exact suffix_contains cs c d t ht

private lemma selected_suffix (c d : List B) (h : cs.IsReduced (c++d)) :
    Selected cs (fun t => t ∈ ρ d) (c++d) := by
  induction c with
  | nil =>
    apply List.pairwise_iff_get.mpr
    intro i j _
    exact fun _ _ => tag_mem cs ((tagged cs d).get_mem j)
  | cons i c ih =>
    apply List.pairwise_cons.mpr
    refine ⟨fun y _ mem _ => ?_, ih (h.drop 1)⟩
    exact False.elim ((List.nodup_cons.mp (IsReduced.nodup_rightInvSeq cs h)).1
      (suffix_contains cs c d _ mem))

theorem selected_below {a : List B} (ra : cs.IsReduced a) (fc : FullyCommutative cs (π a))
    {v : W} (h : Below cs (π a) v) : Selected cs (cs.IsRightInversion v) a := by
  obtain ⟨c,d,hc,ec,hd,ed⟩ := suffix_witness cs h
  rw [← ed,show cs.IsRightInversion (π d) = (fun t => t ∈ ρ d) from
    funext fun t => propext (rightInvSeq_iff cs hd t).symm]
  exact (selected_invariant cs (fc _ _ ra hc rfl ec) _).2.2.mpr (selected_suffix cs c d hc)

theorem realize_selected {a : List B} (ra : cs.IsReduced a) {P : W → Prop}
    (h : Selected cs P a) :
    ∃ v, Below cs (π a) v ∧ ∀ t, cs.IsRightInversion v t ↔ t ∈ ρ a ∧ P t := by
  obtain ⟨c,d,hp,hl,hm,_⟩ := split_selected cs h
  have le := cs.length_mul_le (π c) (π d)
  rw [← hp, ra.eq,hl] at le
  have := cs.length_wordProd_le c
  have := cs.length_wordProd_le d
  have rd : cs.IsReduced d := by unfold CoxeterSystem.IsReduced; omega
  refine ⟨π d,?_,fun t => (rightInvSeq_iff cs rd t).symm.trans (hm t)⟩
  rw [Below, ra.eq,hl,hp,mul_inv_cancel_right]
  omega

end YiboGaoWeylConvexBalance.Cuts
