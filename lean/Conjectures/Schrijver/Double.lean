import Conjectures.Schrijver.Cut
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Analysis.MeanInequalities
namespace SchrijverEulerianOrientations.Cut
open Finset
noncomputable section
open scoped Classical
variable {V I : Type*} [LinearOrder V] [Fintype I] {G : Graph V}
  {s t : Finset V} {f g : I → V}

def E (b : Bool) : V ↪ Bool × V := ⟨fun x => (b,x),fun _ _ h => congrArg Prod.snd h⟩
def layer (s : Finset V) (b : Bool) := s.map (E b)
def two (s : Finset V) := layer s false ∪ layer s true

def double (G : Graph V) (f : I → V) : Graph (Bool × V) where
  adj x y := (x.1=y.1 ∧ G.adj x.2 y.2) ∨ (x.1≠y.1 ∧ ∃ i, f i=x.2 ∧ f i=y.2)
  dec := by unfold DecidableRel; infer_instance
  sym := by
    rintro x y (⟨he,ha⟩|⟨hn,i,hi,hj⟩)
    · exact .inl ⟨he.symm,G.sym ha⟩
    exact .inr ⟨hn.symm,i,hj,hi⟩
  irr := by intro x; simp [G.irr]

@[simp] theorem in_layer {x : V} {a b : Bool} : (a,x) ∈ layer s b ↔ a=b ∧ x ∈ s := by
  rw [layer,mem_map]
  change (∃ i ∈ s, (b,i)=(a,x)) ↔ _
  simp [eq_comm,and_comm]
@[simp] theorem in_two {x : V} {a : Bool} : (a,x) ∈ two s ↔ x ∈ s := by
  cases a <;> simp [two]
theorem layers (s : Finset V) : Disjoint (layer s false) (layer s true) := by
  apply disjoint_left.mpr
  rintro ⟨b,x⟩; simp; grind

theorem dup (h : Bridge G s t f g) : Bridge (double G f) (layer s false) (layer s true)
    (fun i => (false,f i)) (fun i => (true,f i)) := by
  refine ⟨layers s, fun i => by simp [h.left],fun i => by simp [h.left],
    fun _ _ he => h.l_inj (congrArg Prod.snd he),fun _ _ he => h.l_inj (congrArg Prod.snd he),?_⟩
  rintro ⟨a,x⟩ hx ⟨b,y⟩ hy
  obtain ⟨rfl,_⟩ := in_layer.mp hx
  obtain ⟨rfl,_⟩ := in_layer.mp hy
  simp [double]

theorem sameN (G : Graph V) (f : I → V) (s : Finset V) (b) (x : V) :
    (double G f).N (layer s b) (b,x) = layer (G.N s x) b := by
  ext ⟨a,y⟩
  simp only [Graph.mem_N,in_layer]
  by_cases he : a=b
  · subst a; simp [double]
  simp [he]

theorem splitD {W : Type*} [DecidableEq W] (J : Graph W) (u v : Finset W)
      (hd : Disjoint u v) (i : W) :
      J.deg (u ∪ v) i = (J.N u i).card + (J.N v i).card := by
    rw [Graph.deg,Graph.N,filter_union,card_union_of_disjoint
      (hd.mono (filter_subset _ _) (filter_subset _ _))]; rfl

theorem degree (h : Bridge G s t f g) {x} (hx : x ∈ s) (b) :
    (double G f).deg (two s) (b,x) = G.deg (s ∪ t) x := by
  have he : (double G f).N (layer s (!b)) (b,x) = (univ.filter fun i => f i=x).image
      (fun i => (!b,f i)) := by
    ext ⟨a,y⟩
    simp only [Graph.mem_N,in_layer,mem_image,mem_filter,mem_univ,true_and,Prod.mk.injEq]
    cases a <;> cases b <;> simp [double] <;> grind [h.left]
  have hg : G.N t x = (univ.filter fun i => f i=x).image g := by
    ext y
    simp only [Graph.mem_N,mem_image,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨hy,ha⟩ => (h.cross _ hx _ hy).mp ha,
      fun ⟨i,hi,hy⟩ => ⟨hy ▸ h.right i,(h.cross _ hx _ (hy ▸ h.right i)).mpr ⟨i,hi,hy⟩⟩⟩
  have hl : Disjoint (layer s b) (layer s (!b)) := by
    cases b; exact layers s; exact (layers s).symm
  have ht : two s = layer s b ∪ layer s (!b) := by cases b; rfl; exact union_comm _ _
  rw [ht,splitD _ _ _ hl,splitD _ _ _ h.dis,sameN,he,hg,card_image_of_injective,
    card_image_of_injective _ h.r_inj,layer,card_map]
  exact fun _ _ he => h.l_inj (congrArg Prod.snd he)

local instance (priority := high) copyOrder : LinearOrder (Bool × V) :=
  { LinearOrder.lift' toLex toLex.injective with toDecidableEq := inferInstance }

theorem in_copy (G : Graph V) (s : Finset V) (f : I → V) (b : Bool) (σ : Bool × V → F) :
    both (double G f) (layer s b) σ = both G s (fun x => σ (b,x)) := by
  induction s using Finset.induction_on with
  | empty => simp [layer,both,Graph.edges]
  | @insert w s hw ih =>
    have he : layer (insert w s) b = insert (b,w) (layer s b) := map_insert _ _ _
    unfold both at *
    rw [he,(double G f).edges_prod (mem_insert_self _ _) (fun i j => M (σ i) (σ j))
      (fun _ _ => sym _ _),G.edges_prod (mem_insert_self _ _) (fun i j => M (σ (b,i)) (σ (b,j)))
      (fun _ _ => sym _ _),erase_insert hw,erase_insert (show (b,w) ∉ layer s b by simp [hw]),ih,← he,sameN,layer,prod_map]
    rfl

variable [Fintype V]

theorem side_copy (h : Bridge G s t f g) (b : Bool) (z : I → Bool) :
    side (double G f) (layer s b) ((double G f).deg (two s)) (fun i => (b,f i)) z =
      side G s (G.deg (s ∪ t)) f z := by
  let A := half G s (G.deg (s ∪ t)) f z
  have he (σ : Bool × V → F) :
      half (double G f) (layer s b) ((double G f).deg (two s)) (fun i => (b,f i)) z σ =
        A (fun x => σ (b,x)) := by
    unfold A half mass
    rw [in_copy,layer,prod_map]
    congr 2
    exact prod_congr rfl fun i hi => congrArg (fun n => node n (σ (b,i))) (degree h hi b)
  let sw (p : (V → F) × (Bool × V → F)) := ((fun x => p.2 (b,x)),
    fun y : Bool × V => if y.1=b then p.1 y.2 else p.2 y)
  have hs : Function.Involutive sw := by
    intro p
    apply Prod.ext
    · funext i; simp [sw]
    funext ⟨a,x⟩
    by_cases ha : a=b <;> simp [sw,ha]
  have ho := Equiv.sum_comp hs.toPerm (fun p => A p.1)
  change (∑ p : (V → F) × (Bool × V → F), A (fun x => p.2 (b,x))) = _ at ho
  simp only [Fintype.sum_prod_type, sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_fin,F,Hex.F,Nat.cast_pow,Nat.cast_ofNat,← mul_sum] at ho
  unfold side
  simp only [he]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm,mul_comm _ (6^Fintype.card (Bool × V))]
  exact ho

set_option maxHeartbeats 600000 in
theorem square (h : Bridge G s t f g) (hd : ∀ i ∈ s, EvenTo 10 (G.deg (s ∪ t) i)) :
    ((double G f).count (two s):ℝ) = ∑ z, side G s (G.deg (s ∪ t)) f z ^ 2 := by
  have he : ∀ v ∈ two s, EvenTo 10 ((double G f).deg (two s) v) := by
    rintro ⟨a,v⟩ hv
    rw [degree h (in_two.mp hv)]
    exact hd v (in_two.mp hv)
  rw [two,glue (dup h) he]
  exact sum_congr rfl fun z _ => by rw [sq,
    show layer s false ∪ layer s true = two s from rfl,side_copy h false,side_copy h true]

end
end SchrijverEulerianOrientations.Cut
