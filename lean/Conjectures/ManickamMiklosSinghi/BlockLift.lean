import Conjectures.ManickamMiklosSinghi.ProfileCount
import Conjectures.ManickamMiklosSinghi.SevenKEquality

/-! Block averaging and the even bases. -/
namespace ManickamMiklosSinghi
open Finset SevenK
noncomputable section

local instance permFintype (t : ℕ) : Fintype (Equiv.Perm (Fin t)) :=
  Fintype.ofInjective (fun σ : Equiv.Perm (Fin t) => (σ : Fin t → Fin t))
    (fun _ _ h => Equiv.ext (congrFun h))

namespace Blocks

variable {N : ℕ}

def shuffle (A B : Finset (Fin N)) (e : A ≃ B)
    (d : ↥(Aᶜ : Finset (Fin N)) ≃ ↥(Bᶜ : Finset (Fin N))) (i : Fin N) :=
  if h : i ∈ A then (e ⟨i,h⟩).val else (d ⟨i,mem_compl.mpr h⟩).val

theorem undo (A B : Finset (Fin N)) (e : A ≃ B)
    (d : ↥(Aᶜ : Finset (Fin N)) ≃ ↥(Bᶜ : Finset (Fin N))) :
    Function.LeftInverse (shuffle B A e.symm d.symm) (shuffle A B e d) := by
  intro i
  by_cases h : i ∈ A
  · have hi := (e ⟨i,h⟩).property
    simp [shuffle,h,hi]
  · have hi := mem_compl.mp (d ⟨i,mem_compl.mpr h⟩).property
    simp [shuffle,h,hi]

def funEquiv (A B : Finset (Fin N)) (e : A ≃ B)
    (d : ↥(Aᶜ : Finset (Fin N)) ≃ ↥(Bᶜ : Finset (Fin N))) : Equiv.Perm (Fin N) :=
  ⟨shuffle A B e d,shuffle B A e.symm d.symm,undo _ _ _ _,undo B A e.symm d.symm⟩

theorem perm_mem (A B : Finset (Fin N)) (e : A ≃ B)
    (d : ↥(Aᶜ : Finset (Fin N)) ≃ ↥(Bᶜ : Finset (Fin N))) {i : Fin N} (hi : i ∈ A) :
    funEquiv A B e d i ∈ B := by
  change shuffle _ _ _ _ i ∈ B
  rw [shuffle,dif_pos hi]
  exact (e ⟨i,hi⟩).property

theorem transitive (A B : Finset (Fin N)) (h : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin N), A.map σ.toEmbedding = B := by
  let e := Finset.equivOfCardEq h
  let d := Fintype.equivOfCardEq (α:=↥(Aᶜ : Finset (Fin N))) (β:=↥(Bᶜ : Finset (Fin N)))
    (by simp [card_compl,h])
  let σ : Equiv.Perm (Fin N) := funEquiv A B e d
  refine ⟨σ,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  exact perm_mem A B e d ha

theorem uniform (A : Finset (Fin N)) {k : ℕ} (hA : A.card=k)
    (f : Finset (Fin N) → ℝ) :
    av univ (fun σ : Equiv.Perm (Fin N) => f (A.map σ.toEmbedding)) =
      av (univ.powersetCard k) f := by
  let K := (univ : Finset (Fin N)).powersetCard k
  let P := (univ : Finset (Equiv.Perm (Fin N)))
  let F := fun σ : Equiv.Perm (Fin N) => fun S : Finset (Fin N) => f (S.map σ.toEmbedding)
  have he (σ : Equiv.Perm (Fin N)) : av K (F σ) = av K f := by
    have hm : K.map (Finset.mapEmbedding σ.toEmbedding).toEmbedding = K := by
      apply eq_of_subset_of_card_le _ (by rw [card_map])
      intro T hT
      obtain ⟨S,hS,rfl⟩ := mem_map.mp hT
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      change (S.map σ.toEmbedding).card=k
      rw [card_map,(mem_powersetCard.mp hS).2]
    have h := sum_map K (Finset.mapEmbedding σ.toEmbedding).toEmbedding f
    rw [hm] at h
    exact congrArg (fun z : ℝ => z/K.card) h.symm
  have he' (T) (hT : T ∈ K) : av P (fun σ => F σ T) = av P (fun σ => F σ A) := by
    obtain ⟨τ,hτ⟩ := transitive A T (hA.trans (mem_powersetCard.mp hT).2.symm)
    have h := Equiv.sum_comp (Equiv.mulRight τ) (fun σ => F σ A)
    refine congrArg (fun z : ℝ => z/P.card) (Eq.trans ?_ h)
    apply sum_congr rfl
    intro σ _
    dsimp only [F]
    rw [← hτ,map_map]
    rfl
  have hK : K.Nonempty := ⟨A,mem_powersetCard.mpr ⟨subset_univ _,hA⟩⟩
  have hP : P.Nonempty := ⟨1,mem_univ _⟩
  calc
    _ = av K (fun T => av P (fun σ => F σ T)) := by rw [av_congr he',av_const hK]
    _ = av P (fun σ => av K (F σ)) := (Profile.av_swap P K F).symm
    _ = _ := (av_congr (s:=P) (fun σ _ => he σ)).trans (av_const hP _)

theorem av_density {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (x : Fin n → ℝ) :
    (k:ℝ)/n ≤ av (univ.powersetCard k) (score x) ↔
      (n-1).choose (k-1) ≤ (nonnegKSubsets n k x).card := by
  rw [score_count,card_univ,Fintype.card_fin,
    le_div_iff₀ (by exact_mod_cast Nat.choose_pos hkn : (0:ℝ) < n.choose k)]
  have he : (k:ℝ)/n*(n.choose k:ℝ) = ((n-1).choose (k-1):ℝ) := by
    have hn := hk.trans_le hkn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_sub_one,Nat.succ_sub_one,div_mul_eq_mul_div,div_eq_iff hn'.ne',
      mul_comm,mul_comm (↑(a.choose b):ℝ)]
    exact_mod_cast (Nat.add_one_mul_choose_eq a b).symm
  rw [he]
  exact Nat.cast_le

end Blocks

/-- Average over labelled decompositions into equal-size blocks. -/
theorem mms_block_lift {n k : ℕ} (d : ℕ) (hd : 0 < d) (hk : 0 < k)
    (hkn : k ≤ n) (h : MMSHolds n k) : MMSHolds (n*d) (k*d) := by
  intro x hx
  let e := (finProdFinEquiv : Fin n × Fin d ≃ Fin (n*d))
  let P := (univ : Finset (Equiv.Perm (Fin (n*d))))
  let K := (univ : Finset (Fin n)).powersetCard k
  let F := fun σ : Equiv.Perm (Fin (n*d)) => fun S : Finset (Fin n) =>
    score x (((S ×ˢ univ).map e.toEmbedding).map σ.toEmbedding)
  have hlo (σ) : (k:ℝ)/n ≤ av K (F σ) := by
    let y := fun i : Fin n => ∑ j : Fin d, x (σ (e (i,j)))
    have hy : 0 ≤ ∑ i,y i := by
      have hh := Equiv.sum_comp (e.trans σ) x
      rw [Fintype.sum_prod_type] at hh
      exact hx.trans_eq hh.symm
    have he (S) : F σ S = score y S := by
      simp only [F,score,sum_map,sum_product,y]
      rfl
    rw [show F σ = score y from funext he]
    exact (Blocks.av_density hk hkn y).mpr (h y hy)
  have hhi (S) (hs : S ∈ K) : av P (fun σ => F σ S) =
      av (univ.powersetCard (k*d)) (score x) := by
    exact Blocks.uniform ((S ×ˢ univ).map e.toEmbedding)
      (by simp [card_product,(mem_powersetCard.mp hs).2]) _
  have hn := hk.trans_le hkn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (Blocks.av_density (Nat.mul_pos hk hd) (Nat.mul_le_mul_right d hkn) x).mp
  have hp : P.Nonempty := ⟨1,mem_univ _⟩
  have hK : K.Nonempty := slice_ne _ (by simpa using hkn)
  calc
    _ = (k:ℝ)/n := by push_cast; field_simp
    _ ≤ av P (fun σ => av K (F σ)) :=
      (av_const hp _).symm.le.trans (av_mono (fun σ _ => hlo σ))
    _ = _ := by rw [Profile.av_swap P K F,av_congr hhi,av_const hK]

private theorem mms_7_2 : MMSHolds 7 2 := by
  intro x hx
  have he : (7-1).choose (2-1) = 6 := by decide
  rw [he]
  refine Profile.of_rules x 2 (by decide) ?_ hx
  intro r s hr hs p h
  have hp : 0 ≤ p 0 := h.nn 0
  have h1 := h.nn 1
  by_cases hu : 4 ≤ r
  · have hc : (6:ℝ) ≤ r.choose 2 := by
      exact_mod_cast Nat.choose_le_choose 2 hu
    exact hc.trans (le_add_of_nonneg_left (sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (h.nn j)))
  have ht : s = 7-r := by omega
  subst s
  have hd : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hd with rfl|rfl|rfl
  · have c := h.cover [1] (by norm_num [Profile.fits])
    norm_num [Profile.bill,Profile.total,sum_range_succ,Nat.choose] at c ⊢
    linarith
  · have c := h.cover [1,1] (by norm_num [Profile.fits])
    norm_num [Profile.bill,Profile.total,sum_range_succ,Nat.choose] at c ⊢
    linarith
  · have c := h.cover [1,1,1] (by norm_num [Profile.fits])
    norm_num [Profile.bill,Profile.total,sum_range_succ,Nat.choose] at c ⊢
    linarith

theorem mms_28_8 : MMSHolds 28 8 := mms_block_lift 4 (by decide) (by decide) (by decide) mms_7_2

theorem g_28_8 : ExactMinimum 28 8 888030 := by
  have h : (28-1).choose (8-1) = 888030 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  rw [← h]
  exact exact_of_mms (by decide) (by decide) mms_28_8

theorem g_32_8 : ExactMinimum 32 8 2629575 := by
  have h : (32-1).choose (8-1) = 2629575 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  rw [← h]
  exact exact_of_mms (by decide) (by decide)
    (mms_of_dvd (by decide) (by decide) (by decide))

end
end ManickamMiklosSinghi
