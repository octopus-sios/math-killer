import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# The induced five-diamond

Theorem `ramsey` proves the upper bound ⌊53k/12⌋ in the problem posed just
after the D₃,D₄ corollary of Bohman et al. (arXiv:2610.20545v1).
See results/poset-ramsey-five-diamond/PROOF.md for the argument.

Each point of a maximal chain earns 12 for its colour. A transfer of 9
between colours corrects the otherwise excessive contribution of red
intervals of dimension four. We sum scores over the finite space of all
maximal chains, grouping by the extreme hits of each colour in turn.
The colour receiving a transfer in the middle of a four-dimensional interval
has no hit at the next two ranks in either direction, in either order.
-/
noncomputable section
namespace PosetRamseyFiveDiamond
open Finset
open scoped Classical

variable {n k : ℕ}
abbrev Vertex (n : ℕ) := Finset (Fin n)
abbrev Coloring (n k : ℕ) := Vertex n → Fin k

/-- Two ends and five mutually incomparable strict intermediate sets. -/
def HasD5 (f : Coloring n k) : Prop :=
  ∃ A B : Vertex n, ∃ S : Finset (Vertex n),
    5 ≤ S.card ∧ f A = f B ∧
    (∀ X ∈ S, A ⊂ X ∧ X ⊂ B ∧ f X = f A) ∧
    ∀ X ∈ S, ∀ Y ∈ S, X ⊆ Y → X = Y

/-- A maximal chain, kept at its last value beyond rank n. -/
@[ext]
structure Path (n : ℕ) where
  pt : ℕ → Vertex n
  mono : Monotone pt
  size : ∀ i, (pt i).card = min i n

variable (P : Path n)

instance : Nonempty (Path n) := by
  refine ⟨⟨fun i => univ.filter (fun x : Fin n => x.val < i), ?_, ?_⟩⟩
  · intro i j h x hx
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 h⟩
  · intro i
    have e : (univ.filter (fun x : Fin n => x.val < i)).image Fin.val =
        range (min i n) := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, lt_min_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.isLt⟩
      · exact fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩
    rw [← card_image_of_injective _ Fin.val_injective, e, card_range]

instance : Fintype (Path n) :=
  Fintype.ofInjective (fun Q : Path n => fun i : Fin (n+1) => Q.pt i) (by
    intro Q R h
    apply Path.ext
    funext i
    have he := congrFun h (⟨min i n, by omega⟩ : Fin (n+1))
    have step (T : Path n) : T.pt (min i n) = T.pt i := by
      apply eq_of_subset_of_card_le (T.mono (min_le_left _ _))
      simp [T.size]
    change Q.pt (min i n) = R.pt (min i n) at he
    rwa [step, step] at he)

lemma Path.sz {i : ℕ} (h : i ≤ n) : (P.pt i).card = i := by
  rw [P.size, min_eq_left h]

variable (f : Coloring n k) (c : Fin k)

def hitSet : Finset ℕ := (range (n+1)).filter fun i => f (P.pt i) = c

lemma mem_hits {i : ℕ} : i ∈ hitSet P f c ↔ i ≤ n ∧ f (P.pt i) = c := by
  simp [hitSet, Nat.lt_succ_iff]

/-- Index of the min-max partition for colour c; none if the colour is absent. -/
def tag : Option (Vertex n × Vertex n) :=
  if h : (hitSet P f c).Nonempty then
    some (P.pt ((hitSet P f c).min' h), P.pt ((hitSet P f c).max' h))
  else none

/-- A fibre fixes just the extreme red sets. -/
def block (t : Option (Vertex n × Vertex n)) : Finset (Path n) :=
  univ.filter fun Q => tag Q f c = t

structure Window (n : ℕ) where
  A : Vertex n
  B : Vertex n
  l : ℕ
  d : ℕ
  sub : A ⊆ B
  ca : A.card = l
  cb : B.card = l+d
  bd : l+d ≤ n

variable (W : Window n)

def Fits : Prop :=
  P.pt W.l = W.A ∧ P.pt (W.l+W.d) = W.B ∧
    f W.A = c ∧ f W.B = c ∧
    ∀ i ≤ n, f (P.pt i) = c → W.l ≤ i ∧ i ≤ W.l+W.d

lemma fits_iff : Fits P f c W ↔ tag P f c = some (W.A, W.B) := by
  unfold tag
  split
  next h =>
    let s := hitSet P f c
    let a := s.min' h
    let b := s.max' h
    have ha : a ∈ hitSet P f c := min'_mem s h
    have hb : b ∈ hitSet P f c := max'_mem s h
    obtain ⟨han,hac⟩ := (mem_hits P f c).mp ha
    obtain ⟨hbn,hbc⟩ := (mem_hits P f c).mp hb
    change Fits P f c W ↔ some (P.pt a, P.pt b) = some (W.A, W.B)
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨e, e', hc, hc', hh⟩
      have ha' : a = W.l := le_antisymm
        (min'_le _ _ ((mem_hits P f c).mpr ⟨by have := W.bd; omega, by rw [e, hc]⟩))
        (hh _ han hac).1
      have hb' : b = W.l+W.d := le_antisymm (hh _ hbn hbc).2
        (le_max' _ _ ((mem_hits P f c).mpr ⟨W.bd, by rw [e', hc']⟩))
      rw [ha',hb']; exact ⟨e,e'⟩
    · rintro ⟨e,e'⟩
      have ea : a = W.l := by rw [← P.sz han, e, W.ca]
      have eb : b = W.l+W.d := by rw [← P.sz hbn, e', W.cb]
      refine ⟨ea ▸ e, eb ▸ e', e ▸ hac, e' ▸ hbc, ?_⟩
      intro i hi hci
      have hi' := (mem_hits P f c).mpr ⟨hi,hci⟩
      rw [← eb, ← ea]
      exact ⟨min'_le s _ hi', le_max' s _ hi'⟩
  next h =>
    simp only [reduceCtorEq, iff_false]
    rintro ⟨e,_,hc,_⟩
    exact h ⟨W.l,(mem_hits P f c).mpr ⟨by have := W.bd; omega, by rw [e,hc]⟩⟩

def Ω := block f c (some (W.A,W.B))

lemma mem_Ω : P ∈ Ω f c W ↔ Fits P f c W := by
  simp [Ω, block, fits_iff]

def Window.D : Vertex n := W.B \ W.A
lemma Window.nd : W.D.card = W.d := by
  simp [Window.D, card_sdiff_of_subset W.sub, W.ca, W.cb]

/-! ### Symmetry inside the interval -/

private lemma changeSet (S T : Vertex n) (hS : S ⊆ W.D) (hT : T ⊆ W.D)
    (h : S.card = T.card) :
    ∃ e : Equiv.Perm (Fin n), (∀ x ∉ W.D, e x = x) ∧ S.image e = T := by
  let U := S \ T
  let V := T \ S
  have huv : U.card = V.card := by
    simp [U, V, card_sdiff, h, inter_comm S T]
  let g := equivOfCardEq huv
  let p : Fin n → Fin n := fun x =>
    if h : x ∈ U then (g ⟨x,h⟩).val
    else if h : x ∈ V then (g.symm ⟨x,h⟩).val else x
  have u (x : U) : p x = g x := by simp [p, x.property]
  have v (x : V) : p x = g.symm x := by
    have hn : x.val ∉ U := fun hx => (mem_sdiff.mp hx).2 (mem_sdiff.mp x.property).1
    simp [p, hn, x.property]
  have hp : Function.Involutive p := by
    intro x
    by_cases h : x ∈ U
    · change p (p (⟨x,h⟩ : U).val) = x
      rw [u,v,g.symm_apply_apply]
    by_cases h' : x ∈ V
    · change p (p (⟨x,h'⟩ : V).val) = x
      rw [v,u,g.apply_symm_apply]
    simp [p,h,h']
  refine ⟨⟨p,p,hp,hp⟩, ?_, ?_⟩
  · intro x hx
    have hu : x ∉ U := fun m => hx (hS (mem_sdiff.mp m).1)
    have hv : x ∉ V := fun m => hx (hT (mem_sdiff.mp m).1)
    change p x = x
    simp [p, hu, hv]
  · change S.image p = T
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      by_cases m : y ∈ U
      · rw [show p y = _ from u ⟨y,m⟩]
        exact (mem_sdiff.mp (g ⟨y,m⟩).property).1
      have hyt : y ∈ T := Classical.byContradiction fun ht => m (mem_sdiff.mpr ⟨hy,ht⟩)
      simp [p,U,V,hyt,hy]
    · intro hx
      refine ⟨p x, ?_, hp x⟩
      by_cases m : x ∈ V
      · rw [show p x = _ from v ⟨x,m⟩]
        exact (mem_sdiff.mp (g.symm ⟨x,m⟩).property).1
      have hxs : x ∈ S := Classical.byContradiction fun hs => m (mem_sdiff.mpr ⟨hx,hs⟩)
      simp [p,U,V,hxs,hx]

def Path.move (e : Equiv.Perm (Fin n)) : Path n where
  pt i := (P.pt i).image e
  mono _ _ h := image_subset_image (P.mono h)
  size i := by rw [card_image_of_injective _ e.injective, P.size]

lemma move_inj (e : Equiv.Perm (Fin n)) :
    Function.Injective (fun Q : Path n => Q.move e) := by
  intro Q R h
  apply Path.ext
  funext i
  have hi : (Q.pt i).image e = (R.pt i).image e :=
    congrArg (fun T => T.pt i) h
  exact (image_injective e.injective) hi

lemma moveFits (e : Equiv.Perm (Fin n)) (he : ∀ x ∉ W.D, e x = x)
    (h : Fits P f c W) : Fits (P.move e) f c W := by
  obtain ⟨ha,hb,hc,hc',out⟩ := h
  have fix (i) (hi : i ≤ W.l ∨ W.l+W.d ≤ i) :
      (P.move e).pt i = P.pt i := by
    change (P.pt i).image e = P.pt i
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ e.injective])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases h : e x ∈ W.D
    · rcases hi with hlo | hhi
      · have xa : x ∈ W.A := ha ▸ P.mono hlo hx
        have ex := he x (fun m => (mem_sdiff.mp m).2 xa)
        rwa [ex]
      · apply P.mono hhi
        rw [hb]
        exact (mem_sdiff.mp h).1
    · have ex := e.injective (he (e x) h)
      rwa [ex]
  refine ⟨(fix _ (Or.inl le_rfl)).trans ha, (fix _ (Or.inr le_rfl)).trans hb, hc, hc', ?_⟩
  intro i hi hh
  by_cases h : i ≤ W.l ∨ W.l+W.d ≤ i
  · rw [fix _ h] at hh
    exact out i hi hh
  omega

/-- Uniformity for any equivariant choice of a j-subset of the free coordinates. -/
lemma uniform (j : ℕ) (hj : j ≤ W.d) (F : Path n → Vertex n)
    (into : ∀ Q ∈ Ω f c W, F Q ∈ powersetCard j W.D)
    (equiv : ∀ (e : Equiv.Perm (Fin n)), (∀ x ∉ W.D, e x = x) →
      ∀ Q ∈ Ω f c W, F (Q.move e) = (F Q).image e)
    (G : Vertex n → ℚ) :
    (∑ Q ∈ Ω f c W, G (F Q)) =
      (∑ T ∈ powersetCard j W.D, G T) / (W.d.choose j : ℚ) * (Ω f c W).card := by
  let s := powersetCard j W.D
  let size (x : Vertex n) := ((Ω f c W).filter fun Q => F Q = x).card
  have le (x) (hx : x ∈ s) (y) (hy : y ∈ s) : size x ≤ size y := by
    obtain ⟨xs,xc⟩ := mem_powersetCard.mp hx
    obtain ⟨ys,yc⟩ := mem_powersetCard.mp hy
    obtain ⟨e,he,hxy⟩ := changeSet W x y xs ys (xc.trans yc.symm)
    apply card_le_card_of_injOn (fun Q : Path n => Q.move e) _ (move_inj e).injOn
    intro Q hQ
    obtain ⟨hq,hxq⟩ := mem_filter.mp hQ
    exact mem_filter.mpr ⟨(mem_Ω _ _ _ _).mpr
      (moveFits Q f c W e he ((mem_Ω _ _ _ _).mp hq)), by rw [equiv e he Q hq, hxq,hxy]⟩
  have cs : s.card = W.d.choose j := by simp [s, card_powersetCard, W.nd]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by rw [cs]; exact Nat.choose_pos hj)
  have heq (g : Vertex n → ℚ) :
      (∑ Q ∈ Ω f c W, g (F Q)) = (∑ T ∈ s, g T) * size x := by
    rw [← sum_fiberwise_of_maps_to into, sum_mul]
    refine sum_congr rfl ?_
    intro T ht
    calc
      _ = ∑ _Q ∈ (Ω f c W).filter (fun Q => F Q = T), g T :=
        sum_congr rfl fun Q hQ => by rw [(mem_filter.mp hQ).2]
      _ = _ := by
        have e : size T = size x := le_antisymm (le T ht x hx) (le x hx T ht)
        rw [sum_const, nsmul_eq_mul, ← e, mul_comm]
  have hz := heq (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, cs] at hz
  rw [heq G, hz]
  have hpos : (W.d.choose j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  change _ = (∑ T ∈ s, G T) / _ * _
  field_simp

/-- A rank can be indexed from below or from above. -/
def idx (r : Bool) (j : ℕ) := W.l + if r then W.d - j else j
def vert (r : Bool) (T : Vertex n) := if r then W.B \ T else W.A ∪ T
def diff (r : Bool) (X : Vertex n) := if r then W.B \ X else X \ W.A
def delta (r : Bool) (j : ℕ) (Q : Path n) := diff W r (Q.pt (idx W r j))

variable (r : Bool)

lemma vert_range {T : Vertex n} (ht : T ⊆ W.D) :
    W.A ⊆ vert W r T ∧ vert W r T ⊆ W.B ∧
    diff W r (vert W r T) = T := by
  have := W.sub
  unfold Window.D at ht
  cases r <;> simp only [vert,diff, Bool.false_eq_true, ite_false, ite_true] <;> grind

lemma vert_card {T : Vertex n} (ht : T ⊆ W.D) :
    (vert W r T).card = if r then W.l+W.d-T.card else W.l+T.card := by
  obtain ⟨hl,hu,e⟩ := vert_range W r ht
  have cc := congrArg Finset.card e
  cases r
  · change (vert W false T \ W.A).card = _ at cc
    rw [card_sdiff_of_subset hl,W.ca] at cc
    have := card_le_card hl
    rw [W.ca] at this
    simp only [Bool.false_eq_true, ite_false]
    omega
  · change (W.B \ vert W true T).card = _ at cc
    rw [card_sdiff_of_subset hu,W.cb] at cc
    have := card_le_card hu
    rw [W.cb] at this
    simp only [ite_true]
    omega

variable {Q : Path n}

lemma delta_spec {j : ℕ} (hj : j ≤ W.d) (h : Q ∈ Ω f c W) :
    delta W r j Q ∈ powersetCard j W.D ∧
    Q.pt (idx W r j) = vert W r (delta W r j Q) := by
  obtain ⟨ha,hb,_⟩ := (mem_Ω _ _ _ _).mp h
  have hh : W.l ≤ idx W r j ∧ idx W r j ≤ W.l+W.d := by
    unfold idx; split <;> omega
  have hl := Q.mono hh.1
  have hu := Q.mono hh.2
  rw [ha] at hl
  rw [hb] at hu
  have sz := Q.sz (hh.2.trans W.bd)
  refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · unfold delta diff Window.D
    split <;> grind
  · cases r
    · change (Q.pt _ \ W.A).card = j
      rw [card_sdiff_of_subset hl,sz]
      simp [idx,W.ca]
    · change (W.B \ Q.pt _).card = j
      rw [card_sdiff_of_subset hu,sz,W.cb]
      simp only [idx, ite_true]; omega
  · unfold delta diff vert
    split <;> grind

lemma delta_uniform (j : ℕ) (hj : j ≤ W.d) (G : Vertex n → ℚ) :
    (∑ Q ∈ Ω f c W, G (delta W r j Q)) =
      (∑ T ∈ powersetCard j W.D, G T) / (W.d.choose j : ℚ) * (Ω f c W).card := by
  refine uniform f c W j hj _ (fun Q hQ => (delta_spec f c W r hj hQ).1) ?_ G
  intro e he Q hQ
  obtain ⟨ha,hb,_⟩ := (mem_Ω _ _ _ _).mp hQ
  obtain ⟨ha',hb',_⟩ := moveFits Q f c W e he ((mem_Ω _ _ _ _).mp hQ)
  have im (X Y : Vertex n) : (X \ Y).image e = X.image e \ Y.image e := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simp [e.injective.mem_finset_image]
  change (Q.pt W.l).image e = _ at ha'
  change (Q.pt (W.l+W.d)).image e = _ at hb'
  rw [ha] at ha'
  rw [hb] at hb'
  unfold delta diff
  split <;> rw [im] <;> simp only [Path.move,ha',hb']

def red (j : ℕ) := (powersetCard j W.D).filter fun T => f (vert W r T) = c

/-- The diamond obstruction bounds every interior monochromatic rank by four. -/
lemma narrow (h : ¬ HasD5 f) (hA : f W.A = c) (hB : f W.B = c)
    {j : ℕ} (hj : 0 < j) (hjd : j < W.d) :
    (red f c W r j).card ≤ 4 := by
  let s := red f c W r j
  have prop (T) (ht : T ∈ s) :
      T ⊆ W.D ∧ T.card = j ∧ f (vert W r T) = c := by
    simpa [s,red,mem_powersetCard,and_assoc] using ht
  have sz (T) (ht : T ∈ s) :
      (vert W r T).card = if r then W.l+W.d-j else W.l+j := by
    rw [vert_card W r (prop T ht).1,(prop T ht).2.1]
  have hinj : Set.InjOn (vert W r) (s : Set (Vertex n)) := by
    intro X hx Y hy e
    rw [← (vert_range W r (prop X hx).1).2.2, ← (vert_range W r (prop Y hy).1).2.2, e]
  by_contra! h5
  apply h
  refine ⟨W.A,W.B,s.image (vert W r), ?_, hA.trans hB.symm, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    exact h5
  · intro X hX
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hX
    obtain ⟨hl,hu,_⟩ := vert_range W r (prop T ht).1
    refine ⟨⟨hl,fun hm => ?_⟩, ⟨hu,fun hm => ?_⟩, ?_⟩
    · have hh := card_le_card hm
      have hsize := sz T ht
      have := W.ca
      split at hsize <;> omega
    · have hh := card_le_card hm
      have hsize := sz T ht
      have := W.cb
      split at hsize <;> omega
    · exact (prop T ht).2.2.trans hA.symm
  · intro X hX Y hY hxy
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hX
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hY
    exact eq_of_subset_of_card_le hxy (by rw [sz T ht,sz V hv])

/-- Single coordinates giving a red neighbour of the chosen endpoint. -/
def bad := W.D.filter fun x => f (vert W r {x}) = c

lemma bad_size : (red f c W r 1).card = (bad f c W r).card := by
  have eq : red f c W r 1 = (bad f c W r).image (fun x => ({x} : Vertex n)) := by
    ext T
    simp only [red,mem_filter,mem_powersetCard,mem_image,bad,card_eq_one]
    constructor
    · rintro ⟨⟨hs,⟨x,rfl⟩⟩,hc⟩
      exact ⟨x,⟨hs (mem_singleton_self x),hc⟩,rfl⟩
    · rintro ⟨x,⟨hx,hc⟩,rfl⟩
      exact ⟨⟨singleton_subset_iff.mpr hx,⟨x,rfl⟩⟩,hc⟩
  rw [eq,card_image_of_injective _ (show Function.Injective (fun x : Fin n => ({x} : Vertex n)) by intro x y he; simpa using he)]

/-! ### Transfers and rank-wise score estimates -/

/-- All four odd-rank neighbours on each side must match, even off the path. -/
def Solid (A B : Vertex n) : Prop :=
  f A = c ∧ f B = c ∧ ∀ T, A ⊆ T → T ⊆ B →
    (T.card = A.card+1 ∨ T.card+1 = B.card) → f T = c

def sends (i : ℕ) : Prop :=
  2 ≤ i ∧ i+2 ≤ n ∧ f (P.pt i) ≠ c ∧ Solid f c (P.pt (i-2)) (P.pt (i+2))

def paid (i : ℕ) := ∃ z, sends P f z i

def score (i : ℕ) : ℚ :=
  (if f (P.pt i) = c then (if paid P f i then 21 else 12) else 0)
    - (if sends P f c i then 9 else 0)

lemma score_miss {i : ℕ} (h : f (P.pt i) ≠ c) : score P f c i ≤ 0 := by
  unfold score; rw [ite_eq_right h]; split <;> norm_num

lemma sum_score (i : ℕ) : ∑ z, score P f z i = 12 := by
  unfold score
  rw [sum_sub_distrib]
  by_cases h : paid P f i
  · obtain ⟨z,hz⟩ := h
    have ep : paid P f i := ⟨z,hz⟩
    have iff (y) : sends P f y i ↔ z = y :=
      ⟨fun hy => hz.2.2.2.1.symm.trans hy.2.2.2.1, fun he => he ▸ hz⟩
    simp [iff,ep]
    norm_num
  · have hs (y) : ¬ sends P f y i := fun hy => h ⟨y,hy⟩
    simp [hs,h]

lemma paid_near (i j : ℕ) (h : paid P f i) (hj : i ≠ j) (lo : j ≤ i+2) (hi : i ≤ j+2) :
    f (P.pt j) ≠ f (P.pt i) := by
  obtain ⟨z,h2,hn,ne,hA,hB,all⟩ := h
  have he : f (P.pt j) = z := by
    by_cases h : j = i-2
    · rwa [h]
    by_cases h' : j = i+2
    · rwa [h']
    apply all _ (P.mono (by omega)) (P.mono lo)
    rw [P.sz (by omega),P.sz (by omega),P.sz hn]
    omega
  rw [he]
  exact Ne.symm ne

lemma no_paid (h : Fits P f c W) {i : ℕ} (hi : f (P.pt i) = c)
    (close : (W.l < i ∧ i ≤ W.l+2) ∨ (i < W.l+W.d ∧ W.l+W.d ≤ i+2)) :
    ¬ paid P f i := by
  intro hp
  rcases close with lo | hi'
  · exact paid_near P f i W.l hp (by omega) (by omega) lo.2
      ((congrArg f h.1).trans (h.2.2.1.trans hi.symm))
  · exact paid_near P f i (W.l+W.d) hp (by omega) hi'.2 (by omega)
      ((congrArg f h.2.1).trans (h.2.2.2.1.trans hi.symm))

def total (i : ℕ) : ℚ := ∑ Q ∈ Ω f c W, score Q f c i

lemma rank_bound {j : ℕ} (hj : j ≤ W.d) {v : ℚ}
    (hv : v = 21 ∨ v = 12 ∧ 0 < j ∧ j < W.d ∧ (j ≤ 2 ∨ W.d ≤ j+2)) :
    total f c W (idx W r j) ≤
      v * (red f c W r j).card / (W.d.choose j : ℚ) * (Ω f c W).card := by
  let G := fun T => if f (vert W r T) = c then v else 0
  have he : ∑ T ∈ powersetCard j W.D, G T = v * (red f c W r j).card := by
    unfold G red
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [← he, ← delta_uniform f c W r j hj G]
  apply sum_le_sum
  intro Q hQ
  dsimp [G]
  rw [← (delta_spec f c W r hj hQ).2]
  split
  next h =>
    have ns : ¬ sends Q f c (idx W r j) := fun hs => hs.2.2.1 h
    unfold score; rw [ite_eq_left h, ite_eq_right ns, sub_zero]
    rcases hv with rfl | ⟨rfl,h1,h2,h3⟩
    · split <;> norm_num
    · rw [ite_eq_right (no_paid Q f c W ((mem_Ω _ _ _ _).mp hQ) h
        (by unfold idx; split <;> omega))]
  next h => exact score_miss Q f c h

/-- A transfer to an endpoint excludes both coordinate choices for the
first step from that endpoint towards the interior. -/
lemma paid_pair (hd : 3 ≤ W.d)
    (hQ : Q ∈ Ω f c W) (hp : paid Q f (idx W r 0)) :
    delta W r 2 Q ∈ powersetCard 2 (W.D \ bad f c W r) := by
  obtain ⟨ha,hb,hc,hc',_⟩ := (mem_Ω _ _ _ _).mp hQ
  obtain ⟨hs,_⟩ := delta_spec f c W r (show 2 ≤ W.d by omega) hQ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  refine mem_powersetCard.mpr ⟨?_,sz⟩
  intro x hx
  have xd := sub hx
  refine mem_sdiff.mpr ⟨xd,?_⟩
  intro hm
  obtain ⟨_,hxred⟩ := mem_filter.mp hm
  obtain ⟨z,hi,hn,ne,_,_,all⟩ := hp
  have hl := W.bd
  have vt := vert_card W r (singleton_subset_iff.mpr xd)
  obtain ⟨vlo,vhi,_⟩ := vert_range W r (singleton_subset_iff.mpr xd)
  have he : f (Q.pt (idx W r 0)) = c := by
    cases r <;> simp [idx, ha,hb,hc,hc']
  apply ne
  rw [he, ← hxred]
  apply all
  · cases r
    · exact (Q.mono (show idx W false 0 - 2 ≤ W.l by simp [idx])).trans
        (by rw [ha]; exact vlo)
    · change x ∈ W.B \ Q.pt (idx W true 2) at hx
      have hh : idx W true 0 - 2 = idx W true 2 := by simp [idx]; omega
      rw [hh]
      change Q.pt _ ⊆ W.B \ {x}
      have hsub : Q.pt (idx W true 2) ⊆ W.B := by
        rw [← hb]; exact Q.mono (by simp [idx])
      grind
  · cases r
    · change x ∈ Q.pt (W.l+2) \ W.A at hx
      change W.A ∪ {x} ⊆ Q.pt (W.l+2)
      have hsub : W.A ⊆ Q.pt (W.l+2) := by rw [← ha]; exact Q.mono (by omega)
      grind
    · apply vhi.trans
      rw [← hb]
      exact Q.mono (by simp [idx])
  · rw [Q.sz (by omega), Q.sz hn, vt, card_singleton]
    cases r <;> simp [idx]
    omega

def g (d a : ℕ) : ℚ := 12 * a / d + 9 * ((d-a).choose 2 : ℚ) / (d.choose 2 : ℚ)

/-- Endpoint score plus that of the next rank, counting from either side. -/
lemma endpoint (hd : 3 ≤ W.d) :
    total f c W (idx W r 0) + total f c W (idx W r 1) ≤
      (12 + g W.d (bad f c W r).card) * (Ω f c W).card := by
  have h1 := rank_bound f c W r (j:=1) (by omega) (v:=12)
    (.inr ⟨rfl,by omega,by omega,.inl (by omega)⟩)
  rw [bad_size,Nat.choose_one_right] at h1
  let S := W.D \ bad f c W r
  let G := fun T => if T ⊆ S then (9 : ℚ) else 0
  have he : ∑ T ∈ powersetCard 2 W.D, G T =
      9 * ((W.d - (bad f c W r).card).choose 2 : ℚ) := by
    have heq : (powersetCard 2 W.D).filter (· ⊆ S) = powersetCard 2 S := by
      ext T
      simp only [mem_filter,mem_powersetCard]
      have hS : S ⊆ W.D := sdiff_subset
      grind
    have hc : S.card = W.d - (bad f c W r).card := by
      unfold S bad
      rw [card_sdiff_of_subset (filter_subset _ _), W.nd]
    unfold G
    rw [← sum_filter,heq,sum_const,nsmul_eq_mul,card_powersetCard,hc,mul_comm]
  have h0 : total f c W (idx W r 0) ≤
      ∑ Q ∈ Ω f c W, ((12:ℚ) + G (delta W r 2 Q)) := by
    apply sum_le_sum
    intro Q hQ
    unfold score G
    by_cases hp : paid Q f (idx W r 0)
    · have hS : delta W r 2 Q ⊆ S :=
        (mem_powersetCard.mp (paid_pair f c W r hd hQ hp)).1
      rw [ite_eq_left hp,ite_eq_left hS]
      split_ifs <;> norm_num
    · rw [ite_eq_right hp]
      split_ifs <;> norm_num
  rw [sum_add_distrib, sum_const,nsmul_eq_mul,delta_uniform f c W r 2 (by omega) G,he] at h0
  unfold g
  linarith only [h0,h1]

/-! ### The 53-point bound within each block -/

private lemma binTwo (d : ℕ) :
    (d.choose 2 : ℚ) = d*((d:ℚ)-1)/2 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [show (d+1).choose 2 = d.choose 1 + d.choose 2 from Nat.choose_succ_succ d 1]
    rw [Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private lemma largeG {d a : ℕ} (h : 6 ≤ d) (ha : a ≤ 4) : g d a ≤ 9 := by
  have hd : (6:ℚ) ≤ d := by exact_mod_cast h
  have had : a ≤ d := by omega
  unfold g
  rw [binTwo,binTwo,Nat.cast_sub had]
  have h1 : (0:ℚ) < d := by linarith
  have h2 : (0:ℚ) < d-1 := by linarith
  field_simp
  interval_cases a <;> norm_num <;> linarith

private lemma calcG3 {a : ℕ} (h : a ≤ 3) : g 3 a ≤ 12 := by
  interval_cases a <;> norm_num [g,Nat.choose]
private lemma calcG4 {a : ℕ} (h : a ≤ 3) : g 4 a ≤ 9 := by
  interval_cases a <;> norm_num [g,Nat.choose]
private lemma calcG5 {a : ℕ} (h : a ≤ 4) : g 5 a ≤ 48/5 := by
  interval_cases a <;> norm_num [g,Nat.choose]

lemma total_bound (h : ¬ HasD5 f) (hA : f W.A = c) (hB : f W.B = c)
    {j : ℕ} (hj : 0 < j) (hjd : j < W.d) {v : ℚ}
    (hv : v = 21 ∨ v = 12 ∧ (j ≤ 2 ∨ W.d ≤ j+2)) :
    total f c W (W.l+j) ≤ v * 4 / (W.d.choose j : ℚ) * (Ω f c W).card := by
  have hh : v = 21 ∨ v = 12 ∧ 0 < j ∧ j < W.d ∧ (j ≤ 2 ∨ W.d ≤ j+2) := by tauto
  have ht := rank_bound f c W false hjd.le hh
  have hm := narrow f c W false h hA hB hj hjd
  apply ht.trans
  have hnon : 0 ≤ v := by rcases hv with rfl | ⟨rfl,_⟩ <;> norm_num
  gcongr
  exact_mod_cast hm

/-- The exceptional dense four-dimensional case: the expected score at
the middle rank drops from at most 8 to at most 5 after transfers. -/
lemma solid_middle (h : ¬ HasD5 f) (hA : f W.A = c) (hB : f W.B = c)
    (hd : W.d = 4) (hs : Solid f c W.A W.B) :
    total f c W (W.l+2) ≤ 5 * (Ω f c W).card := by
  let G := fun T => if f (vert W false T) = c then (21 : ℚ) else 0
  have he : ∑ T ∈ powersetCard 2 W.D, G T = 21 * (red f c W false 2).card := by
    unfold G red
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have ht : total f c W (W.l+2) ≤
      ∑ Q ∈ Ω f c W, (G (delta W false 2 Q) - 9) := by
    apply sum_le_sum
    intro Q hQ
    have hh := (mem_Ω Q f c W).mp hQ
    have hb := W.bd
    have ee := (delta_spec f c W false (show 2 ≤ W.d by omega) hQ).2
    change Q.pt (W.l+2) = _ at ee
    unfold G score
    rw [← ee]
    by_cases hc : f (Q.pt (W.l+2)) = c
    · have hp := no_paid Q f c W hh hc (.inl (by omega))
      rw [ite_eq_left hc,ite_eq_left hc,ite_eq_right hp]
      split <;> norm_num
    · have send : sends Q f c (W.l+2) := by
        refine ⟨by omega,by omega,hc,?_⟩
        rw [show W.l+2-2 = W.l by omega, show W.l+2+2 = W.l+W.d by omega,hh.1, hh.2.1]
        exact hs
      rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left send]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,
    delta_uniform f c W false 2 (by omega) G,he,hd] at ht
  have hh : ((red f c W false 2).card : ℚ) ≤ 4 := by
    exact_mod_cast narrow f c W false h hA hB (by omega : 0 < 2) (by omega)
  norm_num [Nat.choose] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ ((Ω f c W).card : ℚ))]

lemma full_side (hd : W.d = 4) (hb : (bad f c W r).card = 4)
    {T : Vertex n} (lo : W.A ⊆ T) (hi : T ⊆ W.B)
    (hc : if r then T.card + 1 = W.B.card else T.card = W.A.card+1) :
    f T = c := by
  have eq : bad f c W r = W.D :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [W.nd,hd,hb])
  have ht : (diff W r T).card = 1 := by
    cases r
    · change (T \ W.A).card = _
      rw [card_sdiff_of_subset lo]; simp at hc; omega
    · change (W.B \ T).card = _
      rw [card_sdiff_of_subset hi]; simp at hc; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp ht
  have xd : x ∈ W.D := by
    have hh : x ∈ diff W r T := by rw [hx]; simp
    unfold diff at hh
    unfold Window.D
    split at hh <;> grind
  have hv : vert W r (diff W r T) = T := by
    unfold vert diff
    split <;> grind
  rw [← eq] at xd
  rw [← hv,hx]
  exact (mem_filter.mp xd).2

private lemma tail_num {d : ℕ} (hd : 6 ≤ d) :
    (96:ℚ) / d.choose 2 + ((d-5 : ℕ) : ℚ) * (84 / (d.choose 3 : ℚ)) ≤ 11 := by
  by_cases hh : d = 6
  · subst d; norm_num [Nat.choose]
  have h7 : 7 ≤ d := by omega
  have h2 : (21:ℚ) ≤ d.choose 2 := by
    exact_mod_cast (show 21 ≤ d.choose 2 from Nat.choose_le_choose 2 h7)
  have h3 : 35 * ((d-5 : ℕ) : ℚ) ≤ 2*(d.choose 3 : ℚ) := by
    have hh : ∀ t : ℕ, 7 ≤ t → 35*(t-5) ≤ 2*t.choose 3 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num [Nat.choose]
      | succ t ht ih =>
        have hc : 21 ≤ t.choose 2 := Nat.choose_le_choose 2 ht
        rw [show (t+1).choose 3 = t.choose 2 + t.choose 3 from Nat.choose_succ_succ t 2]
        omega
    exact_mod_cast hh d h7
  have hp : (0:ℚ) < d.choose 3 := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ d)
  have h1 : (96:ℚ) / d.choose 2 ≤ 5 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h4 : ((d-5 : ℕ) : ℚ) * (84 / (d.choose 3 : ℚ)) ≤ 6 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    linarith
  exact (add_le_add h1 h4).trans (by norm_num)

private lemma binThree {d j : ℕ} (hj : 3 ≤ j) (hu : j+3 ≤ d) :
    d.choose 3 ≤ d.choose j := by
  have up : ∀ t, 3 ≤ t → t ≤ d / 2 → d.choose 3 ≤ d.choose t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih =>
      intro hh
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hh : j ≤ d / 2
  · exact up j hj hh
  rw [← Nat.choose_symm (by omega : j ≤ d)]
  exact up _ (by omega) (by omega)

lemma mid_tail (h : ¬ HasD5 f) (hA : f W.A = c) (hB : f W.B = c)
    (hd : 6 ≤ W.d) :
    (∑ i ∈ range (W.d - 3), total f c W (W.l+(2+i))) ≤ 11 * (Ω f c W).card := by
  let m : ℚ := (Ω f c W).card
  have hm : 0 ≤ m := by unfold m; positivity
  have hr : (∑ i ∈ range (W.d - 5), total f c W (W.l+(2+(1+i)))) ≤
      ((W.d - 5 : ℕ) : ℚ) * (84 / (W.d.choose 3 : ℚ) * m) := by
    have e : ((W.d - 5 : ℕ) : ℚ) * (84 / (W.d.choose 3 : ℚ) * m) =
        ∑ _i ∈ range (W.d - 5), (84 / (W.d.choose 3 : ℚ) * m) := by
      rw [sum_const, nsmul_eq_mul, card_range]
    rw [e]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have hh := total_bound f c W h hA hB (j:=2+(1+i)) (by omega) (by omega)
      (v:=21) (.inl rfl)
    apply hh.trans
    have ch : W.d.choose 3 ≤ W.d.choose (2+(1+i)) :=
      binThree (by omega) (by omega)
    have hp : (0:ℚ) < W.d.choose 3 := by
      exact_mod_cast Nat.choose_pos (by omega : 3 ≤ W.d)
    norm_num
    gcongr
  have h2 := total_bound f c W h hA hB (j:=2) (by omega) (by omega)
    (v:=12) (.inr ⟨rfl,.inl le_rfl⟩)
  have he := total_bound f c W h hA hB (j:=W.d-2) (by omega) (by omega)
    (v:=12) (.inr ⟨rfl,.inr (by omega)⟩)
  rw [Nat.choose_symm (by omega : 2 ≤ W.d)] at he
  rw [show W.d-3 = (1+(W.d-5))+1 by omega, sum_range_succ, sum_range_add,
    sum_range_one, show 2+(1+(W.d-5)) = W.d-2 by omega]
  have ht := mul_le_mul_of_nonneg_right (tail_num hd) hm
  dsimp [m] at hr ht
  simp only [Nat.add_zero]
  simp only [div_eq_mul_inv] at hr h2 he ht
  linarith only [hr,h2,he,ht]

lemma window_bound (h : ¬ HasD5 f) (hA : f W.A = c) (hB : f W.B = c) :
    (∑ i ∈ range (W.d+1), total f c W (W.l+i)) ≤ 53 * (Ω f c W).card := by
  let m : ℚ := (Ω f c W).card
  have hm : 0 ≤ m := by unfold m; positivity
  by_cases hd : 3 ≤ W.d
  · have hlo := endpoint f c W false hd
    have hhi := endpoint f c W true hd
    simp only [idx,Bool.false_eq_true,ite_false,ite_true,Nat.sub_zero,Nat.add_zero] at hlo hhi
    let a := (bad f c W false).card
    let b := (bad f c W true).card
    have hsize (r : Bool) : (bad f c W r).card ≤ 4 := by
      rw [← bad_size]
      exact narrow f c W r h hA hB (by omega) (by omega)
    have ha : a ≤ 4 := hsize false
    have hb : b ≤ 4 := hsize true
    let M := ∑ i ∈ range (W.d - 3), total f c W (W.l+(2+i))
    have main : (24 + g W.d a + g W.d b) * m + M ≤ 53*m := by
      by_cases h3 : W.d = 3
      · have hb3 (r) : (bad f c W r).card ≤ 3 :=
          (card_le_card (filter_subset _ _)).trans (by rw [W.nd,h3])
        have hg : 24 + g W.d a + g W.d b ≤ 53 := by
          rw [h3]
          have ga : g 3 a ≤ 12 := calcG3 (hb3 false)
          have gb : g 3 b ≤ 12 := calcG3 (hb3 true)
          linarith
        have hM : M = 0 := by simp [M,h3]
        rw [hM,add_zero]
        exact mul_le_mul_of_nonneg_right hg hm
      by_cases h4 : W.d = 4
      · have hM : M = total f c W (W.l+2) := by simp [M,h4]
        rw [hM,h4]
        by_cases hab : a = 4 ∧ b = 4
        · have hs : Solid f c W.A W.B := by
            refine ⟨hA,hB,?_⟩
            intro T lo hi he
            rcases he with e | e
            · exact full_side f c W false h4 hab.1 lo hi e
            · exact full_side f c W true h4 hab.2 lo hi e
          have ht := solid_middle f c W h hA hB h4 hs
          rw [hab.1,hab.2,show g 4 4 = 12 by norm_num [g,Nat.choose]]
          unfold m; linarith
        · have hg : 24 + g 4 a + g 4 b ≤ 45 := by
            have he : g 4 4 = 12 := by norm_num [g,Nat.choose]
            by_cases ha4 : a = 4
            · rw [ha4,he]; linarith [calcG4 (by omega : b ≤ 3)]
            by_cases hb4 : b = 4
            · rw [hb4,he]; linarith [calcG4 (by omega : a ≤ 3)]
            linarith [calcG4 (by omega : a ≤ 3),calcG4 (by omega : b ≤ 3)]
          have ht := total_bound f c W h hA hB (j:=2) (by omega) (by omega)
            (v:=12) (.inr ⟨rfl,.inl le_rfl⟩)
          rw [h4] at ht
          norm_num [Nat.choose] at ht
          have hu := mul_le_mul_of_nonneg_right hg hm
          unfold m at hu ⊢
          linarith only [hu,ht]
      by_cases h5 : W.d = 5
      · have hg : 24 + g W.d a + g W.d b ≤ 216/5 := by
          rw [h5]; linarith [calcG5 ha,calcG5 hb]
        have h2 := total_bound f c W h hA hB (j:=2) (by omega) (by omega)
          (v:=12) (.inr ⟨rfl,.inl le_rfl⟩)
        have h3' := total_bound f c W h hA hB (j:=3) (by omega) (by omega)
          (v:=12) (.inr ⟨rfl,.inr (by omega)⟩)
        have hM : M = total f c W (W.l+2) + total f c W (W.l+3) := by
          simp [M,h5,sum_range_succ]
        rw [hM]
        rw [h5] at h2 h3'
        norm_num [Nat.choose] at h2 h3'
        have hu := mul_le_mul_of_nonneg_right hg hm
        unfold m at hu hm ⊢
        linarith only [hu,h2,h3',hm]
      have h6 : 6 ≤ W.d := by omega
      have hg : 24 + g W.d a + g W.d b ≤ 42 := by
        linarith [largeG h6 ha, largeG h6 hb]
      have ht : M ≤ 11*m := mid_tail f c W h hA hB h6
      linarith only [ht,mul_le_mul_of_nonneg_right hg hm]
    rw [sum_range_succ, show W.d = (W.d-1)+1 by omega, sum_range_succ]
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ W.d)]
    rw [show W.d-1 = 2+(W.d-3) by omega, sum_range_add, sum_range_succ (n:=1), sum_range_one,
      show 2+(W.d-3) = W.d-1 by omega]
    simp only [Nat.add_zero]
    unfold M m a b at main
    linarith only [main,hlo,hhi]
  · have small (i : ℕ) (hi : i ≤ W.d) : total f c W (W.l+i) ≤ (if W.d = 0 then 21 else 12)*m := by
      have hu : total f c W (W.l+i) ≤ ∑ _Q ∈ Ω f c W, (if W.d = 0 then 21 else 12 : ℚ) := by
        apply sum_le_sum
        intro Q hQ
        by_cases hc : f (Q.pt (W.l+i)) = c
        · by_cases hz : W.d = 0
          · unfold score; split_ifs <;> norm_num
          have hp := no_paid Q f c W ((mem_Ω Q f c W).mp hQ) hc (by omega)
          unfold score; rw [ite_eq_right hp,ite_eq_right hz]; split_ifs <;> norm_num
        · exact (score_miss Q f c hc).trans (by split <;> norm_num)
      rw [sum_const,nsmul_eq_mul,mul_comm] at hu
      exact hu
    apply (sum_le_sum (s:=range (W.d+1)) (fun i hi => small i (by have := mem_range.mp hi; omega))).trans
    rw [sum_const,nsmul_eq_mul,card_range]
    have h2 : W.d ≤ 2 := by omega
    change _ ≤ 53*m
    generalize W.d = d at *
    interval_cases d <;> norm_num <;> linarith

/-! ### Sum first over blocks, then over colours -/

def mass : ℚ := ∑ i ∈ range (n+1), score P f c i

lemma inside (hp : Fits P f c W) :
    mass P f c ≤ ∑ j ∈ range (W.d+1), score P f c (W.l+j) := by
  have hb := W.bd
  have zero (i) (hi : i ≤ n) (ho : i < W.l ∨ W.l+W.d < i) :
      score P f c i ≤ 0 := by
    apply score_miss
    intro he
    have := hp.2.2.2.2 i hi he
    omega
  unfold mass
  rw [show n+1 = W.l + ((W.d+1)+(n-(W.l+W.d))) by omega, sum_range_add,
    sum_range_add (n:=W.d+1)]
  have left : ∑ i ∈ range W.l, score P f c i ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have := mem_range.mp hi
    exact zero i (by omega) (.inl this)
  have right : ∑ i ∈ range (n-(W.l+W.d)), score P f c (W.l+(W.d+1+i)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have := mem_range.mp hi
    exact zero _ (by omega) (.inr (by omega))
  linarith

lemma block_bound (h : ¬ HasD5 f) (t : Option (Vertex n × Vertex n)) :
    ∑ Q ∈ block f c t, mass Q f c ≤ ∑ _Q ∈ block f c t, (53:ℚ) := by
  rcases t with _ | ⟨A,B⟩
  · apply sum_le_sum
    intro Q hQ
    have he := (mem_filter.mp hQ).2
    have hm : mass Q f c ≤ 0 := by
      apply sum_nonpos
      intro i hi
      apply score_miss
      intro hit
      have hh : (hitSet Q f c).Nonempty :=
        ⟨i,(mem_hits Q f c).mpr ⟨by have := mem_range.mp hi; omega,hit⟩⟩
      simp [tag,hh] at he
    exact hm.trans (by norm_num)
  · by_cases hb : (block f c (some (A,B))).Nonempty
    · obtain ⟨Q,hQ⟩ := hb
      have he := (mem_filter.mp hQ).2
      unfold tag at he
      split at he
      next hne =>
        simp only [Option.some.injEq,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        let l := (hitSet Q f c).min' hne
        let u := (hitSet Q f c).max' hne
        have hl : l ∈ hitSet Q f c := min'_mem _ _
        have hu : u ∈ hitSet Q f c := max'_mem _ _
        have hlu : l ≤ u := min'_le _ _ hu
        obtain ⟨ln,lc⟩ := (mem_hits Q f c).mp hl
        obtain ⟨un,uc⟩ := (mem_hits Q f c).mp hu
        let w : Window n := ⟨Q.pt l,Q.pt u,l,u-l,Q.mono hlu,Q.sz ln,
          by rw [Q.sz un]; omega,by omega⟩
        change ∑ P ∈ Ω f c w, mass P f c ≤ ∑ _P ∈ Ω f c w, (53:ℚ)
        apply (sum_le_sum (fun P hp => inside P f c w ((mem_Ω P f c w).mp hp))).trans
        rw [sum_comm, sum_const,nsmul_eq_mul,mul_comm]
        exact window_bound f c w h lc uc
      next => contradiction
    · simp [not_nonempty_iff_eq_empty.mp hb]

theorem avoidance (h : ¬ HasD5 f) : 12 * (n+1) ≤ 53*k := by
  have per (z : Fin k) : ∑ P : Path n, mass P f z ≤ ∑ _P : Path n, (53:ℚ) := by
    have hh := sum_le_sum (s:=univ) (fun t _ => block_bound f z h t)
    unfold block at hh
    rw [sum_fiberwise, sum_fiberwise] at hh
    exact hh
  have chain (Q : Path n) : ∑ z : Fin k, mass Q f z = 12 * ((n:ℚ)+1) := by
    unfold mass
    rw [sum_comm]
    simp only [sum_score,sum_const,card_range,nsmul_eq_mul]
    push_cast; ring
  have ht := sum_le_sum (s:=univ) (fun z _ => per z)
  rw [sum_comm] at ht
  simp only [chain,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at ht
  have hn : (0:ℚ) < Fintype.card (Path n) := by exact_mod_cast Fintype.card_pos
  have he : (12:ℚ) * (n+1) ≤ 53*k := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [ht]
  exact_mod_cast he

/-- The upper bound on the k-colour induced Ramsey number of the five-diamond. -/
theorem ramsey (k : ℕ) (χ : Coloring (53*k/12) k) : HasD5 χ := by
  by_contra h
  have := avoidance χ h
  omega

end PosetRamseyFiveDiamond
