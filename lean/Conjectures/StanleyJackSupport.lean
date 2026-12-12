import Conjectures.StanleyJackIntegral
import Conjectures.StanleyJackSpecialize

/-!
# Dominance in actual variables

For each set of k variables, the degree on that set is at most the
sum of the k largest row lengths. This gives all the dominance
inequalities at once, independently of the order of the variables.
-/

namespace StanleyJackNearPieri.Exchange
open Finset Power MvPolynomial
open scoped Classical Pointwise
noncomputable section

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

def limited (p : Rows N) (F : MvPolynomial σ Q) :=
  ∀ m ∈ F.support, (∑ x, m x) = boxes p ∧
    ∀ (T : Finset σ) (s : Finset (Fin N)), Top s → T.card=s.card →
      ∑ x ∈ T, m x ≤ ∑ i ∈ s, p i

omit [DecidableEq σ] in
private theorem scale_lim {p : Rows N} {F : MvPolynomial σ Q} (h : limited p F) (a : Q) :
    limited p (C a * F) := by
  intro m hm
  rw [mem_support_iff, coeff_C_mul] at hm
  exact h _ (mem_support_iff.mpr (mul_ne_zero_iff.mp hm).2)

private theorem add_lim {p : Rows N} {F G : MvPolynomial σ Q}
    (h : limited p F) (k : limited p G) : limited p (F+G) := by
  intro m hm
  have hs : (F+G).support ⊆ F.support ∪ G.support := by
    first | exact MvPolynomial.support_add F G | exact MvPolynomial.support_add
  exact (mem_union.mp (hs hm)).elim (h m) (k m)

omit [Fintype σ] in
private theorem degree_indicator (T A : Finset σ) :
    (∑ x ∈ T, (∑ i ∈ A, Finsupp.single i (1:ℕ)) x) = (T ∩ A).card := by
  have he (x : σ) : (∑ i ∈ A, Finsupp.single i (1:ℕ)) x = if x ∈ A then 1 else 0 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply,eq_comm]
  simp only [he,sum_boole,filter_mem_eq_inter,Nat.cast_id]

private theorem column_lim {p : Rows N} {F : MvPolynomial σ Q} (h : limited p F)
    (r : Finset (Fin N)) (hr : Top r) :
    limited (addBoxes p r) (esymm σ Q r.card * F) := by
  intro m hm
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  rw [support_esymm] at ha
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
  obtain ⟨he,hf⟩ := h b hb
  have hs := (mem_powersetCard.mp hA).2
  constructor
  · simp only [Finsupp.add_apply,sum_add_distrib,degree_indicator,univ_inter,he,hs,boxes_add]
    omega
  · intro T s ht hc
    simp only [Finsupp.add_apply,sum_add_distrib,degree_indicator,top_add]
    have hx := hf T s ht hc
    have hu : (T ∩ A).card ≤ (s ∩ r).card := by
      rcases nested ht hr with hsr|hrs
      · rw [inter_eq_left.mpr hsr, ← hc]
        exact card_le_card inter_subset_left
      · rw [inter_eq_right.mpr hrs, ← hs]
        exact card_le_card inter_subset_right
    omega

omit [DecidableEq σ] in
private theorem scale_eval (a : Q) (n : ℕ) (g : Cycles → Q) :
    specialize σ (encode n (fun s => a*g s)) = C a * specialize σ (encode n g) := by
  unfold specialize
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [encode,map_mul]
  ring

theorem triangular_support {p : Rows N} {g} (h : Triangular p g) :
    limited p (specialize σ (encode (boxes p) g)) := by
  induction h with
  | start =>
    have he : boxes (0 : Rows N) = 0 := by simp [boxes]
    rw [he]
    have hv : specialize σ (encode 0 emptyCycle) = 1 := by
      simp [specialize,encode,emptyCycle,elem,z,psumPart]
    rw [hv]
    intro m hm
    rw [support_one,mem_singleton] at hm
    subst m
    simp [boxes]
  | zero => simp [limited,specialize,encode]
  | @add p f g _ _ hf hg =>
    have he : specialize σ (encode (boxes p) (fun s => f s+g s)) =
        specialize σ (encode (boxes p) f) + specialize σ (encode (boxes p) g) := by
      simp only [specialize,encode,mul_add,map_add,add_mul,sum_add_distrib]
    rw [he]
    exact add_lim hf hg
  | scale a _ ih =>
    rw [scale_eval]
    exact scale_lim ih a
  | @column p g r hr _ ih =>
    rw [boxes_add,Nat.add_comm,encode_cut,specialize_mul,specialize_elem]
    exact column_lim ih r hr
  | @lower p q g he hd _ ih =>
    rw [← he]
    intro m hm
    obtain ⟨ht,hg⟩ := ih m hm
    exact ⟨ht.trans he,fun T s hs hts => (hg T s hs hts).trans (hd s hs)⟩

theorem integral_support (n : ℕ) {p : Rows N} (hp : p ∈ shapes N n) :
    limited p (specialize σ (scaled n p)) := by
  obtain ⟨hm,hb⟩ := mem_shapes.mp hp
  subst n
  have he : specialize σ (scaled (boxes p) p) =
      C (H p) * specialize σ (encode (boxes p) (cycles p)) := by
    unfold specialize
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [scaled,map_mul,monic,mul_assoc]
  rw [he]
  exact scale_lim (triangular_support (cycles_triangular p hm)) _

end
end StanleyJackNearPieri.Exchange
