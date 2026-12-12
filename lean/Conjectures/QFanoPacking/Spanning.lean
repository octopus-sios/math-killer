import Conjectures.QFanoPacking.Grid

/-! Spanning case of Kurz. Good foci are those whose incident blocks are
all totally isotropic. They are pairwise orthogonal by the disjoint spread
obstruction. To count the blocks they use, add one good focus at a time:
at most three of its five blocks can have been counted before. -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]

variable {H F B C U W : Space E} {K : Finset (Space E)} {b : Form E} {x y : E}

lemma Section.star_sum (k : Section H K) (p : x ∈ pts H) (s : Finset (Space E))
    (l : s ⊆ through K x) (A : Finset E) (n : 0 ∉ A) (m : x ∉ A) :
    ∑ B ∈ s, cnt A (· ∈ B) ≤ #A := by
  rw [flip s A (fun B y => y ∈ B)]
  have g : ∀ y ∈ A, cnt s (y ∈ ·) ≤ 1 := by
    intro y h
    apply cle.mpr
    intro B i u C j v
    exact k.toPacking.same (mt.mp (l i)).1 (mt.mp (l j)).1
      (mp.mpr ⟨by rintro rfl; contradiction,u,v⟩)
      (mp.mpr ⟨(mp.mp p).1,(mt.mp (l i)).2,(mt.mp (l j)).2⟩)
      (by rintro rfl; contradiction)
  simpa using sl g

lemma Section.one_inner (k : Section H K) (f : FocalAt H K x F)
    (u : U ≤ F) (e : d U = 4) (m : x ∈ U) :
    ∃ B ∈ K, x ∈ B ∧ B ≤ U := by
  let A := (pts U).erase x
  have p := (mem_filter.mp (f.focus k)).1
  have g : ∀ y ∈ A, 1 ≤ cnt (through K x) (y ∈ ·) := by
    intro y h
    obtain ⟨B,i,j,l⟩ := f.cover k y (u (mp.mp (mem_erase.mp h).2).2)
    exact cpos.mpr ⟨B,mt.mpr ⟨i,j⟩,l⟩
  have t := sl g
  rw [flip A (through K x) (fun y B => y ∈ B),sum_const,smul_eq_mul] at t
  by_contra! no
  have r : ∀ B ∈ through K x, cnt A (· ∈ B) = 2 := by
    intro B h
    obtain ⟨i,j⟩ := mt.mp h
    have dB := cut ((f.iff k i).mpr j) u (by rw [f.2.1,e]) (no B i j)
    rw [k.dim i] at dB
    have a : cnt A (· ∈ B) = #((pts (B ⊓ U)).erase x) := by
      unfold cnt A; congr 1; ext; simp; tauto
    rw [a,card_erase_of_mem (mp.mpr ⟨f.2.2.1,j,m⟩ : x ∈ pts (B ⊓ U)),cp,
      show d (B ⊓ U) = 2 by omega]; decide
  rw [se r,k.five p,show #A = 14 by
    rw [card_erase_of_mem (mp.mpr ⟨f.2.2.1,m⟩ : x ∈ pts U),cp,e]; decide] at t
  omega

lemma Alt.nonTI (a : Alt b F) (u : B ≤ F) (e : d B = 3)
    (n : ¬TI b B) : d (orth b B B) = 1 := by
  have g : Alt b B := fun _ h => a (u h)
  obtain ⟨C,_,v,_,_,w⟩ := g.lagrange bot_le (by intro x hx; simp at hx; simp [hx])
  have l := strict (inf_le_left : orth b B B ≤ B) (fun t => n (ti_iff.mpr t.ge))
  change d (orth b B B) < d B at l
  omega

lemma Polar.foot (g : Polar H K F b) (p : x ∈ foc H K) (i : B ∈ K)
    (u : B ≤ F) (v : x ∈ B) : x ∈ pts (orth b B B) := by
  obtain ⟨G,f⟩ := (mem_filter.mp p).2
  exact mp.mpr ⟨f.2.2.1,mo.mpr ⟨v,fun _ h => (g.flat f (u h)).mpr (((f.iff g.toSection i).mpr v) h)⟩⟩

lemma Polar.multi (g : Polar H K F b) (i : B ∈ K) (u : B ≤ F)
    (l : 1 < cnt (foc H K) (· ∈ B)) : TI b B := by
  by_contra n
  obtain ⟨x,p,m,y,q,v,r⟩ := ctwo.mp l
  exact r (unique_pt (g.alt.nonTI u (g.dim i) n).le (g.foot p i u m) (g.foot q i u v))

def good (K : Finset (Space E)) (b : Form E) (x : E) := ∀ B ∈ K, x ∈ B → TI b B

namespace Polar
variable (g : Polar H K H b) (z : d (orth b H H) = 0)
include g z

lemma other (p : x ∈ foc H K) (n : ¬good K b x) :
    2 ≤ cnt K (fun B => x ∈ B ∧ ¬TI b B) := by
  obtain ⟨G,h⟩ := (mem_filter.mp p).2
  unfold good at n
  push Not at n
  obtain ⟨B,i,j,m⟩ := n
  have t := (h.iff g.toSection i).mpr j
  unfold TI at m
  push Not at m
  obtain ⟨u,l,v,r,a⟩ := m
  have w := half (b u) G (fun q => a (q (t r)))
  rw [h.2.1] at w
  have y : x ∈ G ⊓ (b u).ker := ⟨t j,show b u x = 0 from
    (g.alt.sym (g.sub i l) (g.sub i j)).trans ((g.flat h (g.sub i l)).mpr (t l))⟩
  obtain ⟨C,c,d',e⟩ := g.toSection.one_inner h inf_le_left (by omega) y
  have ne : B ≠ C := by rintro rfl; exact a (e r).2
  apply ctwo.mpr
  refine ⟨B,i,⟨j,fun h => a (h l r)⟩,C,c,⟨d',?_⟩,ne⟩
  intro ti
  obtain ⟨W,o,s,_,eq,w'⟩ := g.alt.lagrange (g.sub c) ti
  have eq' := de o (by rw [g.dim c]; have := g.six; omega)
  subst W
  have uc : u ∈ C := eq ▸ (mo.mpr ⟨g.sub i l,fun _ f => (e f).2⟩ : u ∈ orth b H C)
  have ux : u = x := unique_pt (g.meet i c ne)
    (mp.mpr ⟨by rintro rfl; simp at a,l,uc⟩) (mp.mpr ⟨h.2.2.1,j,d'⟩)
  subst u
  exact a ((g.flat h (g.sub i r)).mpr (t r))

omit z in
lemma slice (f : FocalAt H K x F) (a : good K b x) (u : U ≤ F) (e : d U = 4)
    (n : x ∉ U) : ∃ S, spread b ⊥ U S ∧ ∀ L ∈ S, ∃ B ∈ K, x ∈ B ∧ L ≤ B := by
  let S := (through K x).image (fun B => B ⊓ U)
  have w : ∀ L ∈ S, ∃ B ∈ K, x ∈ B ∧ L = B ⊓ U := by
    intro L h
    obtain ⟨B,m,rfl⟩ := mem_image.mp h
    exact ⟨B,(mt.mp m).1,(mt.mp m).2,rfl⟩
  have t : ∀ L ∈ S, node b ⊥ U L := by
    intro L h
    obtain ⟨B,m,r,rfl⟩ := w _ h
    have dB := cut ((f.iff g.toSection m).mpr r) u (by rw [f.2.1,e]) (fun l => n (l r))
    rw [g.dim m] at dB
    exact ⟨bot_le,inf_le_right,by rw [(dz _).mpr rfl]; omega,
      fun _ i _ j => a B m r i.1 j.1⟩
  refine ⟨S,⟨t,?_⟩,?_⟩
  · intro P p
    obtain ⟨y,h⟩ := card_pos.mp (show 0 < #(fiber ⊥ P) by rw [fiber_ct p]; positivity)
    have r := (mq.mp p).2.2 (mf.mp h).1
    obtain ⟨B,m,l,j⟩ := f.cover g.toSection y (u r)
    have pl : P ≤ B ⊓ U := by rw [← project p h]; exact sup_le bot_le (ptl ⟨j,r⟩)
    refine uniq.mpr ⟨B ⊓ U,⟨mem_image.mpr ⟨B,mt.mpr ⟨m,l⟩,rfl⟩,pl⟩,?_⟩
    rintro L ⟨o,v⟩
    obtain ⟨C,c,d',rfl⟩ := w _ o
    have y0 : y ≠ 0 := by intro z; exact (mf.mp h).2 (by simp [z])
    have eq := g.toPacking.same c m
      (mp.mpr ⟨y0,(v (mf.mp h).1).1,j⟩) (mp.mpr ⟨f.2.2.1,d',l⟩)
      (by rintro rfl; contradiction)
    rw [eq]
  · intro L h
    obtain ⟨B,m,r,rfl⟩ := w _ h
    exact ⟨B,m,r,inf_le_left⟩

lemma friendly (p : x ∈ foc H K) (q : y ∈ foc H K) (a : good K b x) (c : good K b y) :
    b x y = 0 := by
  by_contra v
  obtain ⟨G,f⟩ := (mem_filter.mp p).2
  obtain ⟨J,h⟩ := (mem_filter.mp q).2
  have i := (mp.mp (g.incl p)).2
  have j := (mp.mp (g.incl q)).2
  have xg := (g.flat f i).mp (g.alt i)
  have yj := (g.flat h j).mp (g.alt j)
  have nx : x ∉ J := fun m => v ((g.alt.sym i j).trans ((g.flat h i).mpr m))
  have ny := (g.flat f j).not.mp v
  let U := G ⊓ J
  have e : d U = 4 := by
    have l := cut f.1 h.1 (by rw [g.six,h.2.1]) (fun l => nx (l xg))
    rw [f.2.1] at l; unfold U; omega
  have sx : x ∉ U := fun m => nx m.2
  have sy : y ∉ U := fun m => ny m.1
  have u : U ≤ H := inf_le_left.trans f.1
  have t : Quad b ⊥ U := by
    refine ⟨fun _ m => g.alt (u m),?_,by rw [e,(dz _).mpr rfl]⟩
    apply le_bot_iff.mp
    intro w m
    obtain ⟨r,l⟩ := mo.mp m
    have wh := u r
    have k : U ⊔ pt x = G := de (sup_le inf_le_left (ptl xg)) (by rw [plus sx,e,f.2.1])
    have o : G ⊔ pt y = H := de (sup_le f.1 (ptl j)) (by rw [plus ny,g.six,f.2.1])
    have d' : H ≤ (b w).ker := by
      have j' : G ≤ (b w).ker := by
        rw [← k]
        exact sup_le (fun _ m => l _ m) (ptl ((g.alt.sym wh i).trans ((g.flat f wh).mpr r.1)))
      exact o ▸ (sup_le j' (ptl ((g.alt.sym wh j).trans ((g.flat h wh).mpr r.2))))
    rw [← (dz _).mp z]
    exact mo.mpr ⟨wh,fun _ m => d' m⟩
  obtain ⟨S,s,l⟩ := g.slice f a inf_le_left e sx
  obtain ⟨T,t',m⟩ := g.slice h c inf_le_right e sy
  obtain ⟨D,d'⟩ := grid_of t s
  apply d'.obstruction t'
  apply disjoint_left.mpr
  intro L tl sl
  obtain ⟨B,b',xb,lb⟩ := l L sl
  obtain ⟨C,c',yc,lc⟩ := m L tl
  have eq := g.toPacking.eq b' c' lb lc (by rw [(s.1 _ sl).2.2.1]; omega)
  exact ny (((f.iff g.toSection b').mpr xb) (eq.symm ▸ yc))
end Polar

lemma cnt_filter {α : Type*} (T : Finset α) (P : α → Prop) [DecidablePred P] :
    cnt T P = #(T.filter P) := by
  unfold cnt
  congr 1
  ext; simp
lemma star_hit (k : Section H K) (l : d W ≤ 3) (p : x ∈ pts H) (u : x ∈ W)
    (T : Finset E) (t : T ⊆ pts W) (n : x ∉ T) :
    cnt (through K x) (fun B => ∃ y ∈ T, y ∈ B) ≤ min #T 3 := by
  let S := (through K x).filter (fun B => ∃ y ∈ T, y ∈ B)
  have f : S ⊆ through K x := filter_subset _ _
  have g : ∀ B ∈ S, 1 ≤ cnt T (· ∈ B) := fun _ h => cpos.mpr (mem_filter.mp h).2
  have h : ∀ B ∈ S, 2 ≤ cnt ((pts W).erase x) (· ∈ B) := by
    intro B i
    obtain ⟨y,j,v⟩ := (mem_filter.mp i).2
    have r := (mt.mp (f i)).2
    have m : x ∈ pts (W ⊓ B) := mp.mpr ⟨(mp.mp p).1,u,r⟩
    have w := mp.mp (t j)
    have z := two m (mp.mpr ⟨w.1,w.2,v⟩ : y ∈ pts (W ⊓ B)) (by rintro rfl; contradiction)
    have eq : cnt ((pts W).erase x) (· ∈ B) = #((pts (W ⊓ B)).erase x) := by
      unfold cnt; congr 1; ext; simp; tauto
    rw [eq,card_erase_of_mem m,cp]
    have := Nat.pow_le_pow_right (n:=2) (by decide) z; omega
  have a := (sl g).trans (k.star_sum p S f T (fun e => (mp.mp (t e)).1 rfl) n)
  have b := (sl h).trans (k.star_sum p S f ((pts W).erase x) (by simp) (notMem_erase _ _))
  rw [sum_const,smul_eq_mul] at a
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mp.mpr ⟨(mp.mp p).1,u⟩),cp] at b
  have := Nat.pow_le_pow_right (n:=2) (by decide) l
  rw [cnt_filter]; change #S ≤ _; omega

lemma many_good (k : Section H K) (l : d W ≤ 3) (s : W ≤ H)
    (T : Finset E) (t : T ⊆ pts W) :
    2 * #T + min (3 * #T) (min (#T + 3) 6) ≤ cnt K (fun B => ∃ y ∈ T, y ∈ B) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T n ih =>
    have i := t (mem_insert_self _ _)
    have r : T ⊆ pts W := (subset_insert _ _).trans t
    have z := star_hit k l (pm s i) (mp.mp i).2 T r n
    let A := K.filter (fun B => ∃ y ∈ T, y ∈ B)
    let X := through K x
    have w : cnt K (fun B => ∃ y ∈ insert x T, y ∈ B) = #(X ∪ A) := by
      unfold cnt; congr 1; ext; simp [X,A]; tauto
    have u : cnt (through K x) (fun B => ∃ y ∈ T, y ∈ B) = #(X ∩ A) := by
      unfold cnt; congr 1; ext; simp [X,A]; tauto
    have g := ih r
    rw [cnt_filter] at g
    change _ ≤ #A at g
    have e : #X = 5 := k.five (pm s i)
    have := card_union_add_card_inter X A
    rw [u] at z
    rw [card_insert_of_notMem n,w]; omega

lemma span_ti (a : Alt b H) {T : Finset E} (s : T ⊆ pts H)
    (v : ∀ x ∈ T, ∀ y ∈ T, b x y = 0) :
    ∃ W ≤ H, TI b W ∧ T ⊆ pts W ∧ 2*d W = d H + d (orth b H H) := by
  let U := span 𝔽 (T : Set E)
  have u : U ≤ H := span_le.mpr fun _ h => (mp.mp (s h)).2
  have t : TI b U := by
    intro x h y i
    have z : U ≤ (b y).ker := by
      refine span_le.mpr fun w hw => ?_
      have z' : U ≤ (b w).ker := span_le.mpr fun _ hy => v _ hw _ hy
      exact LinearMap.mem_ker.mpr ((a.sym (u i) (mp.mp (s hw)).2).trans (z' i))
    exact (a.sym (u h) (u i)).trans (z h)
  obtain ⟨W,l,r,j,_,g⟩ := a.lagrange u t
  exact ⟨W,r,j,fun _ h => mp.mpr ⟨(mp.mp (s h)).1,l (subset_span h)⟩,g⟩

/-- The spanning bound of Kurz, with the polarity constructed on H. -/
theorem Polar.spanning (g : Polar H K H b) (z : d (orth b H H) = 0) :
    #(foc H K) ≤ 19 := by
  let S := foc H K
  let T := S.filter (good K b)
  have f : T ⊆ S := filter_subset _ _
  have s : T ⊆ pts H := f.trans g.incl
  have t : ∀ x ∈ T, ∀ y ∈ T, b x y = 0 := fun _ h _ j =>
    g.friendly z (f h) (f j) (mem_filter.mp h).2 (mem_filter.mp j).2
  obtain ⟨W,l,_,r,e⟩ := span_ti g.alt s t
  rw [z,g.six] at e
  have u := many_good g.toSection (by omega : d W ≤ 3) l T r
  have v : cnt K (fun B => ∃ y ∈ T, y ∈ B) ≤ cnt K (TI b) := by
    apply cm
    rintro B i ⟨x,p,m⟩
    exact (mem_filter.mp p).2 _ i m
  have a : ∀ x ∈ S, 2 ≤ cnt K (fun B => x ∈ B ∧ ¬TI b B) +
      (if good K b x then 1 else 0)*2 := by
    intro x h
    split
    · omega
    · next n => have := g.other z h n; omega
  have d' : ∀ B ∈ K, cnt S (fun x => x ∈ B ∧ ¬TI b B) ≤ if TI b B then 0 else 1 := by
    intro B i
    split
    · next h => simp [cnt,h]
    · next n =>
        apply le_trans (cm (Q:=fun x => x ∈ B) (fun _ _ h => h.1))
        exact le_of_not_gt (fun w => n (g.multi i (g.sub i) w))
  have m := sl a
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_mul,ind,
    flip S K (fun x B => x ∈ B ∧ ¬TI b B)] at m
  have o := sl d'
  have eq : ∑ B ∈ K, (if TI b B then 0 else 1) = cnt K (fun B => ¬TI b B) := by
    rw [← ind]; apply sum_congr rfl; intro B h; by_cases q : TI b B <;> simp [q]
  rw [eq] at o
  have w := flip S K (fun x B => x ∈ B)
  have y : ∀ B ∈ K, cnt S (· ∈ B) ≤ 1 + (if TI b B then 1 else 0)*6 := by
    intro B i
    split
    · have h : cnt S (· ∈ B) ≤ #(pts B) := card_le_card fun _ p =>
        mp.mpr ⟨(mp.mp (g.incl (mem_filter.mp p).1)).1,(mem_filter.mp p).2⟩
      rw [cp,g.dim i] at h; omega
    · next n => exact le_of_not_gt (fun w => n (g.multi i (g.sub i) w))
  have h := sl y
  rw [← w,se (s:=S) (f:=fun x => cnt K (x ∈ ·)) (fun _ p => g.five (g.incl p)),
    sum_add_distrib,← sum_mul,ind,sum_const,smul_eq_mul,g.toSection.blocks] at h
  have j := spl K (TI b)
  rw [g.toSection.blocks] at j
  change #S * 2 ≤ _ + #T*2 at m
  change #S ≤ 19
  omega
end QFanoPacking
