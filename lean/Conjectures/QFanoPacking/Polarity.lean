import Conjectures.QFanoPacking.Basic

/-! Interpolate the focal hyperplane functionals on the span of the foci.
Double counting orthogonal pairs gives the dimension identity. A maximal
totally isotropic subspace then gives the parity of the rank. -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]

abbrev Form (E : Type*) [AddCommGroup E] [Module 𝔽 E] := E →ₗ[𝔽] E →ₗ[𝔽] 𝔽
def orth (b : Form E) (F U : Space E) : Space E := F ⊓ U.dualAnnihilator.comap b
def TI (b : Form E) (A : Space E) := ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → b x y = 0
def Alt (b : Form E) (F : Space E) := ∀ ⦃x⦄, x ∈ F → b x x = 0

variable {b : Form E} {F A B H : Space E} {x y : E}
lemma mo : x ∈ orth b F A ↔ x ∈ F ∧ ∀ y ∈ A, b x y = 0 := by
  simp [orth, Submodule.mem_dualAnnihilator]
lemma bit (x : 𝔽) : x = 0 ∨ x = 1 := by revert x; decide
lemma beq {x y : 𝔽} (h : x = 0 ↔ y = 0) : x = y := by
  rcases bit x with a|a <;> rcases bit y with c|c <;> simp_all
lemma Alt.sym (a : Alt b F) (u : x ∈ F) (v : y ∈ F) : b x y = b y x := by
  have t := a (F.add_mem u v)
  simp only [map_add, LinearMap.add_apply,a u,a v,zero_add,add_zero] at t
  exact add_left_cancel (t.trans (addself (b y x)).symm)

lemma rel (h : A ≤ F) : Module.finrank 𝔽 (A.comap F.subtype) = d A := by
  have l : (A.comap F.subtype).map F.subtype = A := by
    ext x; exact ⟨fun ⟨y,hy,e⟩ => e ▸ (show F.subtype y ∈ A from hy),
      fun hx => ⟨⟨x,h hx⟩,hx,rfl⟩⟩
  have e := ((A.comap F.subtype).equivMapOfInjective F.subtype F.subtype_injective).finrank_eq
  rw [l] at e; exact e

lemma half (g : E →ₗ[𝔽] 𝔽) (F : Space E) (h : ¬ F ≤ g.ker) :
    d (F ⊓ g.ker) + 1 = d F := by
  have n : g.comp F.subtype ≠ 0 := by
    intro e
    exact h fun x hx => LinearMap.mem_ker.mpr (DFunLike.congr_fun e (⟨x,hx⟩ : F))
  have t := Module.Dual.finrank_ker_add_one_of_ne_zero n
  have r : (g.comp F.subtype).ker = (F ⊓ g.ker).comap F.subtype := by
    ext y; simp
  rw [r,rel inf_le_left] at t; exact t

lemma zero_pairs (b : Form E) (F A : Space E) :
    2 * ∑ x ∈ vs F, cnt (vs A) (fun y => b x y = 0) =
      (#(vs F) + #(vs (orth b F A))) * #(vs A) := by
  have u : ∀ x ∈ vs F, 2 * cnt (vs A) (fun y => b x y = 0) =
      (1 + if x ∈ orth b F A then 1 else 0)*#(vs A) := by
    intro x h
    have r : cnt (vs A) (fun y => b x y = 0) = #(vs (A ⊓ (b x).ker)) := by
      rw [cnt]; congr 1; ext; simp
    rw [r,cv,cv]
    have w : x ∈ orth b F A ↔ A ≤ (b x).ker := by
      rw [mo,and_iff_right (mv.mp h)]
      exact ⟨fun g y hy => g y hy,fun g y hy => g hy⟩
    split
    · next a => rw [inf_eq_left.mpr (w.mp a)]
    · next a =>
        conv_rhs => rw [← half (b x) A (w.not.mp a),pow_succ]
        ring
  have v : (vs F).filter (· ∈ orth b F A) = vs (orth b F A) := by
    ext; simp [mo]
  rw [Finset.mul_sum,sum_congr rfl u,← sum_mul,sum_add_distrib,ind,cnt,v]
  simp

lemma Alt.dim (a : Alt b F) (u : A ≤ F) (v : B ≤ F) :
    d (orth b A B) + d B = d (orth b B A) + d A := by
  have t := zero_pairs b A B
  rw [flip (vs A) (vs B) (fun x y => b x y = 0)] at t
  have g : ∀ y ∈ vs B, cnt (vs A) (fun x => b x y = 0) =
      cnt (vs A) (fun x => b y x = 0) :=
    fun _ hy => ce fun _ hx => by rw [a.sym (u (mv.mp hx)) (v (mv.mp hy))]
  rw [sum_congr rfl g,zero_pairs,add_mul,add_mul,mul_comm #(vs B) #(vs A),
    add_right_inj] at t
  simp only [cv,← pow_add] at t
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) t.symm

lemma ti_iff : TI b A ↔ A ≤ orth b A A := by
  exact ⟨fun h _ hx => mo.mpr ⟨hx,fun _ hy => h hx hy⟩,
    fun h _ hx _ hy => (mo.mp (h hx)).2 _ hy⟩

lemma Alt.extend (a : Alt b F) (u : A ≤ F) (t : TI b A) (p : x ∈ orth b F A) :
    TI b (A ⊔ pt x) := by
  obtain ⟨m,r⟩ := mo.mp p
  have w : A ⊔ pt x ≤ F := sup_le u (ptl m)
  intro y hy z hz
  have g : A ⊔ pt x ≤ (b y).ker := by
    apply sup_le
    · intro v hv
      have l : A ⊔ pt x ≤ (b v).ker := sup_le (fun i hi => t hv hi)
        (ptl (show b v x = 0 by rw [a.sym (u hv) m,r _ hv]))
      exact LinearMap.mem_ker.mpr ((a.sym (w hy) (u hv)).trans (l hy))
    · have l : A ⊔ pt x ≤ (b x).ker := sup_le (fun _ hi => r _ hi) (ptl (a m))
      exact ptl ((a.sym (w hy) m).trans (l hy))
  exact g hz

lemma Alt.lagrange (a : Alt b F) (u : A ≤ F) (t : TI b A) :
    ∃ B, A ≤ B ∧ B ≤ F ∧ TI b B ∧ orth b F B = B ∧
      2*d B = d F + d (orth b F F) := by
  let S := univ.filter (fun B : Space E => A ≤ B ∧ B ≤ F ∧ TI b B)
  obtain ⟨B,h,m⟩ := exists_max_image S d ⟨A,mem_filter.mpr ⟨mem_univ _,le_rfl,u,t⟩⟩
  obtain ⟨j,l,g⟩ := (mem_filter.mp h).2
  have r : orth b F B = B := by
    refine le_antisymm ?_ (fun _ hy => mo.mpr ⟨l hy,fun _ hz => g hy hz⟩)
    intro x hx
    by_contra n
    have z := m (B ⊔ pt x) (mem_filter.mpr ⟨mem_univ _,j.trans le_sup_left,
      sup_le l (ptl (mo.mp hx).1),a.extend l g hx⟩)
    rw [plus n] at z; omega
  have s : orth b B F = orth b F F := by
    refine le_antisymm (fun _ hy => mo.mpr ⟨l (mo.mp hy).1,(mo.mp hy).2⟩) ?_
    intro x hx
    obtain ⟨i,q⟩ := mo.mp hx
    exact mo.mpr ⟨r ▸ (mo.mpr ⟨i,fun y hy => q y (l hy)⟩ : x ∈ orth b F B),q⟩
  have w := a.dim le_rfl l
  rw [r,s] at w
  exact ⟨B,j,l,g,r,by omega⟩

lemma hyper (h : A ≤ H) (e : d A + 1 = d H) :
    ∃ g : E →ₗ[𝔽] 𝔽, ∀ x ∈ H, g x = 0 ↔ x ∈ A := by
  let W := A.comap H.subtype
  have t : W < ⊤ := lt_top_iff_ne_top.mpr fun w => by
    have r := rel h
    change Module.finrank 𝔽 W = _ at r
    rw [w,finrank_top] at r
    change d H = _ at r; omega
  obtain ⟨f,n,l⟩ := W.exists_le_ker_of_lt_top t
  have m : W = f.ker := de l (by
    have := rel h; have z := Module.Dual.finrank_ker_add_one_of_ne_zero n
    change d W = d A at this
    change d f.ker + 1 = d H at z; omega)
  obtain ⟨g,u⟩ := f.exists_extend
  refine ⟨g,fun x hx => ?_⟩
  change (g.comp H.subtype) ⟨x,hx⟩ = 0 ↔ (⟨x,hx⟩ : H) ∈ W
  rw [u,m,LinearMap.mem_ker]

lemma interpolation (T : Set E) (g : E → E →ₗ[𝔽] 𝔽)
    (s : ∀ x ∈ T, ∀ y ∈ T, g x y = g y x) (z : ∀ x ∈ T, g x x = 0) :
    ∃ b : Form E, Alt b (span 𝔽 T) ∧ ∀ x ∈ T, ∀ y ∈ span 𝔽 T, b x y = g x y := by
  obtain ⟨U,u,e,i⟩ := exists_linearIndependent 𝔽 T
  have j : LinearIndepOn 𝔽 id U := i
  let B := Module.Basis.extend j
  let b := B.constr 𝔽 (fun x => g x.val)
  have l : ∀ x ∈ U, b x = g x := by
    intro x hx
    have r := B.constr_basis 𝔽 (fun x => g x.val) ⟨x,j.subset_extend (Set.subset_univ U) hx⟩
    simp only [B,Module.Basis.extend_apply_self] at r
    exact r
  have w : ∀ x ∈ T, ∀ y ∈ span 𝔽 U, b y x = g x y := by
    intro x hx y hy
    induction hy using span_induction with
    | mem y hy => rw [l y hy,s _ (u hy) _ hx]
    | zero => simp
    | add _ _ _ _ ih jh => simp [ih,jh]
    | smul _ _ _ ih => simp [ih]
  have sym : ∀ x ∈ span 𝔽 U, ∀ y ∈ span 𝔽 U, b y x = b x y := by
    intro x hx y hy
    induction hx using span_induction with
    | mem x hx => rw [l x hx,w _ (u hx) _ hy]
    | zero => simp
    | add _ _ _ _ ih jh => simp [ih,jh]
    | smul _ _ _ ih => simp [ih]
  rw [← e]
  refine ⟨b,?_,fun x hx y hy => (sym _ (by rw [e]; exact subset_span hx) _ hy).symm.trans (w _ hx _ hy)⟩
  intro x hx
  induction hx using span_induction with
  | mem x hx => rw [l x hx,z _ (u hx)]
  | zero => simp
  | add x y hx hy ih jh =>
    simp only [map_add,LinearMap.add_apply,ih,jh,zero_add,add_zero,sym _ hx _ hy,addself]
  | smul _ _ _ ih => simp [ih]

variable {K : Finset (Space E)}
structure Polar (H : Space E) (K : Finset (Space E)) (F : Space E) (b : Form E) : Prop
    extends Section H K where
  subF : F ≤ H
  incl : foc H K ⊆ pts F
  alt : Alt b F
  flat : ∀ ⦃x G⦄, FocalAt H K x G → ∀ ⦃y⦄, y ∈ F → (b x y = 0 ↔ y ∈ G)

theorem Section.polar (k : Section H K) (m : 20 ≤ #(foc H K)) :
    ∃ F b, Polar H K F b ∧
      (F = H ∧ d (orth b F F) = 0 ∨ d F = 5 ∧ d (orth b F F) = 1) := by
  let T := foc H K
  let F := span 𝔽 (T : Set E)
  have f : F ≤ H := span_le.mpr fun _ h => (mp.mp (mem_filter.mp h).1).2
  have t : T ⊆ pts F := fun _ h => mp.mpr ⟨(mp.mp (mem_filter.mp h).1).1,subset_span h⟩
  have a : ∀ x : E, x ∈ T → ∃ (G : Space E) (g : E →ₗ[𝔽] 𝔽),
      FocalAt H K x G ∧ ∀ y ∈ H, g y = 0 ↔ y ∈ G := by
    intro x h
    obtain ⟨G,u⟩ := (mem_filter.mp h).2
    obtain ⟨g,w⟩ := hyper u.1 (by rw [u.2.1,k.six])
    exact ⟨G,g,u,w⟩
  choose! G g h z using a
  have s : ∀ x ∈ T, ∀ y ∈ T, g x y = g y x := by
    intro x hx y hy
    apply beq
    rw [z x hx y (f (mp.mp (t hy)).2),z y hy x (f (mp.mp (t hx)).2)]
    constructor
    · intro r
      obtain ⟨B,i,u,v⟩ := (h x hx).cover k y r
      exact ((h y hy).iff k i).mpr v u
    · intro r
      obtain ⟨B,i,u,v⟩ := (h y hy).cover k x r
      exact ((h x hx).iff k i).mpr v u
  have p : ∀ x ∈ T, g x x = 0 := by
    intro x hx
    obtain ⟨B,i,u,_⟩ := (h x hx).cover k 0 (G x).zero_mem
    exact (z x hx x (k.sub i u)).mpr (((h x hx).iff k i).mpr u u)
  obtain ⟨b,alt,w⟩ := interpolation T g s p
  have pol : Polar H K F b := by
    refine ⟨k,f,t,alt,?_⟩
    intro x U l y v
    have r := l.focus k
    rw [l.flat (h _ r) k,w _ r _ v,z x r y (f v)]
  let R := orth b F F
  have rf : R ≤ F := inf_le_left
  let D := (R.comap H.subtype).dualAnnihilator
  let j := fun x => (g x).comp H.subtype
  let _ : Finite (Module.Dual 𝔽 H) := Finite.of_injective (fun g : Module.Dual 𝔽 H => (g : H → 𝔽)) DFunLike.coe_injective
  have big : 20 ≤ #(vs D) := by
    refine m.trans (card_le_card_of_injOn j ?_ ?_)
    · intro x hx
      apply mv.mpr
      rw [Submodule.mem_dualAnnihilator]
      intro y hy
      have u := mo.mp (show y.val ∈ R from hy)
      change g x y.val = 0
      rw [← w x hx _ u.1, alt.sym (mp.mp (t hx)).2 u.1,u.2 _ (mp.mp (t hx)).2]
    · intro x hx y hy eq
      have v : G x = G y := by
        have i : ∀ w ∈ H, w ∈ G x ↔ w ∈ G y := by
          intro w hw
          rw [← z x hx w hw,← z y hy w hw]
          exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun eq (⟨w,hw⟩ : H)))
        exact le_antisymm (fun _ hw => (i _ ((h x hx).1 hw)).mp hw)
          (fun _ hw => (i _ ((h y hy).1 hw)).mpr hw)
      exact (h x hx).unique (v.symm ▸ h y hy) k
  rw [cv] at big
  have dD : 5 ≤ d D := by
    by_contra! r
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show d D ≤ 4 by omega); omega
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq (R.comap H.subtype)
  rw [rel (rf.trans f)] at dim
  change d (orth b F F) + d D = d H at dim
  have low : 5 ≤ d F := by
    have u := m.trans (card_le_card t)
    rw [cp] at u
    by_contra! r
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show d F ≤ 4 by omega); omega
  obtain ⟨B,_,_,_,_,v⟩ := pol.alt.lagrange bot_le (by
    intro x hx; simp at hx; simp [hx])
  have := dm f
  have := k.six
  exact ⟨F,b,pol,by
    by_cases q : d F = 6
    · exact Or.inl ⟨de f (by omega),by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩⟩
end QFanoPacking
