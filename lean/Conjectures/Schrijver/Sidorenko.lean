import Conjectures.Schrijver.Biclique
import Conjectures.Schrijver.Independent

/-! Triangle-free deletion. Split the product into independent stars
and an untouched part, retaining the zero-degree factors. -/
namespace SchrijverEulerianOrientations
open Finset
noncomputable section

variable {V : Type*} [LinearOrder V] {G : Graph V} {s : Finset V} {w : V}

def Graph.Free (G : Graph V) (s : Finset V) := ∀ w ∈ s, G.Indep (G.N s w)

namespace Bi
def A (G : Graph V) (s : Finset V) (f : V → ℝ) (g : V → V → ℝ) :=
  (∏ i ∈ s, f i) * ∏ e ∈ G.edges s, g e.1 e.2

theorem extract {I : Finset V} (h : I ⊆ s) (hi : G.Indep I)
    (f : V → ℝ) (g : V → V → ℝ) (hg : ∀ i j, g i j = g j i) :
    A G s f g = (∏ i ∈ I, f i * ∏ j ∈ G.N s i, g i j) * A G (s \ I) f g := by
  induction I using Finset.induction_on generalizing s with
  | empty => simp
  | @insert w I hw ih =>
    have hw' := h (mem_insert_self _ _)
    have hs : I ⊆ s.erase w := fun i h' => mem_erase.mpr
      ⟨by rintro rfl; contradiction,h (mem_insert_of_mem h')⟩
    have hu : G.Indep I := fun i ha j hb => hi i (mem_insert_of_mem ha) j (mem_insert_of_mem hb)
    have hn (i) (ha : i ∈ I) : G.N (s.erase w) i = G.N s i := by
      ext j
      simp only [Graph.mem_N,mem_erase]
      have hno := hi i (mem_insert_of_mem ha) w (mem_insert_self _ _)
      grind
    have ht : s.erase w \ I = s \ insert w I := by ext; simp; tauto
    have hh := ih hs hu
    rw [ht, prod_congr rfl (fun i ha => show f i * (∏ j ∈ G.N (s.erase w) i, g i j) =
      _ from congrArg (fun t => f i * ∏ j ∈ t, g i j) (hn i ha))] at hh
    rw [prod_insert hw, mul_assoc,← hh,A,A,← mul_prod_erase _ _ hw',G.edges_prod hw' g hg]
    ring

variable (G s) (u : V → Weight)
def iso (i : V) := if G.deg s i = 0 then ∑ x, wt (u i) x else 1
def link (i j : V) := B (G.deg s i) (G.deg s j) (u i) (u j)
def cap := A G s (iso G s u) (link G s u)
def around (i : V) := iso G s u i * ∏ j ∈ G.N s i, link G s u i j
theorem lsym (i j) : link G s u i j = link G s u j i := B_sym _ _ _ _
theorem inn (i) : 0 ≤ iso G s u i := by
  unfold iso
  split
  · exact sum_nonneg fun _ _ => nw _ _
  exact zero_le_one
theorem ann (i) : 0 ≤ around G s u i :=
  mul_nonneg (inn _ _ _ _) (prod_nonneg fun _ _ => B_nn _ _ _ _)

variable {G s u}

theorem split_cap {I : Finset V} (h : I ⊆ s) (hi : G.Indep I) (u : V → Weight) :
    cap G s u = (∏ i ∈ I, around G s u i) *
      A G (s \ I) (iso G s u) (link G s u) :=
  extract h hi _ _ (lsym _ _ _)

theorem path_star (hw : w ∈ s) (hf : G.Free s) (hm : ∀ i ∈ s, G.deg s i ≤ G.deg s w)
    (u : V → Weight) (i) (hi : i ∈ G.N s w) :
    ∑ x, wt (u w) x *
      around G (s.erase w) (Four.sys.next G u w x) i ^ G.deg s w ≤
      around G s u i ^ G.deg s w := by
  let a := G.deg s w
  let t := s.erase w
  let b := G.deg t i
  have ha : 0 < G.deg s w := card_pos.mpr ⟨i,hi⟩
  obtain ⟨hi',hwi⟩ := G.mem_N.mp hi
  have hd : G.deg s i = b+1 := by
    have := System.adj_pos hw hwi
    unfold b t; rw [G.deg_erase hw,ite_eq_left hwi]; omega
  have ht : G.N s i = insert w (G.N t i) := by
    ext j
    simp only [Graph.mem_N,t,mem_erase,mem_insert]
    have := G.sym hwi
    grind
  have ho : around G s u i = B a (b+1) (u w) (u i) *
      ∏ j ∈ G.N t i, B (b+1) (G.deg s j) (u i) (u j) := by
    rw [around,iso,ht,prod_insert (by simp [t]),lsym]
    simp [link,hd,a]
  have hx (x : Color) : around G t (Four.sys.next G u w x) i =
      (if b=0 then ∑ y, wt (pin (u i) x) y else 1) *
      ∏ j ∈ G.N t i, B b (G.deg s j) (pin (u i) x) (u j) := by
    have hei : Four.sys.next G u w x i = pin (u i) x := by rw [System.next,ite_eq_left hwi]; rfl
    rw [around,iso,hei]
    congr 1
    apply prod_congr rfl
    intro j hj
    obtain ⟨hj',hij⟩ := G.mem_N.mp hj
    have hn : ¬G.adj w j := fun h =>
      hf w hw i hi j (G.mem_N.mpr ⟨mem_of_mem_erase hj',h⟩) hij
    rw [link,hei,G.deg_erase hw j,ite_eq_right hn,System.next,ite_eq_right hn]
  rw [ho]
  change (∑ x, wt (u w) x * around G t (Four.sys.next G u w x) i ^ a) ≤ _
  simp only [hx]
  by_cases hb : b=0
  · have he : G.N t i = ∅ := card_eq_zero.mp hb
    simp only [hb,he,ite_true,prod_empty,mul_one,zero_add]
    exact (leaf ha _ _).le
  simp only [ite_eq_right hb,one_mul,← prod_pow,mul_pow]
  let r (x) (j) := B b (G.deg s j) (pin (u i) x) (u j)
  let q (j) := B (b+1) (G.deg s j) (u i) (u j)
  apply weakStar (G.N t i) (Nat.pos_of_ne_zero hb) (wt (u w)) (fun x j => r x j ^ a)
    (B a (b+1) (u w) (u i) ^ a) (fun j => q j ^ a) (nw _)
    (fun _ _ _ => pow_nonneg (B_nn _ _ _ _) _) (fun _ _ => pow_nonneg (B_nn _ _ _ _) _)
  intro j hj
  obtain ⟨hj',hij⟩ := G.mem_N.mp hj
  have hh := path (u w) (u i) (u j) (Nat.pos_of_ne_zero hb)
    (System.adj_pos hi' hij) (hm _ (mem_of_mem_erase hj'))
  change (∑ x, wt (u w) x * (r x j ^ a)^b) ≤ _ * (q j ^ a)^b
  rw [mul_pow,mul_comm] at hh
  simpa only [r,q,a,← pow_mul,Nat.mul_comm] using hh

theorem cap_step (hw : w ∈ s) (hf : G.Free s) (hm : ∀ i ∈ s, G.deg s i ≤ G.deg s w)
    (u : V → Weight) :
    (∑ x, wt (u w) x * cap G (s.erase w) (Four.sys.next G u w x)) ≤ cap G s u := by
  let t := s.erase w
  let I := G.N s w
  let z := t \ I
  let f := iso G s u
  let g := link G s u
  have ht : I ⊆ t := by
    intro i hi
    obtain ⟨hi',ha⟩ := G.mem_N.mp hi
    exact mem_erase.mpr ⟨by rintro rfl; exact G.irr _ ha,hi'⟩
  have hI := hf w hw
  have hz : 0 ≤ A G z f g := mul_nonneg (prod_nonneg fun _ _ => inn _ _ _ _)
    (prod_nonneg fun _ _ => B_nn _ _ _ _)
  have he (x) : cap G t (Four.sys.next G u w x) =
      (∏ i ∈ I, around G t (Four.sys.next G u w x) i) * A G z f g := by
    rw [split_cap ht hI]
    have hl (i) (hi : i ∈ z) :
        G.deg t i = G.deg s i ∧ Four.sys.next G u w x i = u i := by
      obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
      have ha : ¬ G.adj w i := fun ha => hn (G.mem_N.mpr ⟨mem_of_mem_erase hi',ha⟩)
      simp [t,G.deg_erase hw,System.next,ha]
    congr 1
    unfold A
    congr 1
    · unfold f; exact prod_congr rfl fun i hi => by rw [iso,iso,(hl i hi).1,(hl i hi).2]
    · apply prod_congr rfl
      intro e hj
      obtain ⟨⟨hi,hj⟩,_⟩ := G.mem_edges.mp hj
      unfold g
      rw [link,link,(hl _ hi).1,(hl _ hi).2,(hl _ hj).1,(hl _ hj).2]
  have ho : cap G s u = f w * (∏ i ∈ I, around G s u i) * A G z f g := by
    have hu : cap G s u = f w * (∏ i ∈ I, g w i) * A G t f g := by
      change A G s f g = _
      rw [A,A,← mul_prod_erase _ _ hw,G.edges_prod hw g (lsym _ _ _)]
      unfold t I; ring
    rw [hu,extract ht hI f g (lsym _ _ _),← mul_assoc, mul_assoc (f w),
      ← prod_mul_distrib]
    congr 2
    apply prod_congr rfl
    intro i hi
    have hh : G.N s i = insert w (G.N t i) := by
      have := G.sym (G.mem_N.mp hi).2
      ext j; simp only [Graph.mem_N,t,mem_erase,mem_insert]; grind
    rw [around,hh,prod_insert (by simp [t]),lsym]
    unfold f g; ring
  change (∑ x, wt (u w) x * cap G t (Four.sys.next G u w x)) ≤ _
  simp only [ho,he,← mul_assoc,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ hz
  by_cases hp : 0 < G.deg s w
  · have hh : f w = 1 := ite_eq_right hp.ne'
    rw [hh]
    exact weakStar I hp (wt (u w)) (fun x => around G t (Four.sys.next G u w x))
      1 (around G s u) (nw _) (fun _ _ _ => ann _ _ _ _) (fun _ _ => ann _ _ _ _)
      (fun i hi => by rw [one_mul]; exact path_star hw hf hm u i hi)
  have hi : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hp)
  simp [hi,f,iso,Nat.eq_zero_of_not_pos hp]

theorem reverse_sidorenko [Fintype V] (hf : G.Free s) (u : V → Weight) :
    Four.sys.Z G s u ≤ cap G s u := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; simp [System.Z,cap,A,Graph.edges]
    obtain ⟨w,hw,hm⟩ := s.exists_max_image (G.deg s) h
    have hn : G.Free (s.erase w) := by
      intro x hx i hi j hj
      have he : G.N (s.erase w) x ⊆ G.N s x := filter_subset_filter _ (erase_subset _ _)
      exact hf x (mem_of_mem_erase hx) i (he hi) j (he hj)
    rw [System.recur hw]
    apply le_trans _ (cap_step hw hf hm u)
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (ih _ (erase_ssubset hw) hn _) (nw _ _)

end Bi
end
end SchrijverEulerianOrientations
