import Conjectures.DefantDilatedTreeNarayana.Contract
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-! # Tensor products in disjoint variables -/
noncomputable section
namespace TreeNarayana
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option linter.unusedSectionVars false
variable {f : Arr I} {g : Arr J}

def mass (p : I → ℕ) := ∑ i, p i

@[simp] theorem mass_inc (p : I → ℕ) (i : I) : mass (p + e i) = mass p + 1 := by
  simp [mass, e, Pi.single_apply, sum_add_distrib]

def Pure (f : Arr I) (d : ℕ) := ∀ p, f p ≠ 0 → mass p = d

def tensor (f : Arr I) (g : Arr J) (p : I ⊕ J → ℕ) := f (p ∘ Sum.inl) * g (p ∘ Sum.inr)

open Sum

def join (p : I → ℕ) (q : J → ℕ) := Sum.elim p q

@[simp] theorem joinL (p : I → ℕ) (q : J → ℕ) (i : I) : join p q (inl i) = p i := rfl
@[simp] theorem joinR (p : I → ℕ) (q : J → ℕ) (j : J) : join p q (inr j) = q j := rfl

@[simp] theorem tensor_join (f : Arr I) (g : Arr J) (p : I → ℕ) (q : J → ℕ) :
    tensor f g (join p q) = f p * g q := rfl

@[simp] theorem jl (p : I → ℕ) (q : J → ℕ) (i : I) :
    join p q + e (inl i) = join (p + e i) q := by
  funext j; cases j <;> simp [e,Pi.single_apply]

@[simp] theorem jr (p : I → ℕ) (q : J → ℕ) (i : J) :
    join p q + e (inr i) = join p (q + e i) := by
  funext j; cases j <;> simp [e,Pi.single_apply]

theorem join_surj (p : I ⊕ J → ℕ) : ∃ a b, p = join a b :=
  ⟨p ∘ inl, p ∘ inr, by funext i; cases i <;> rfl⟩

theorem bil_tensor (f : Arr I) (g : Arr J) (p : I → ℕ) (q : J → ℕ) (v : I ⊕ J → ℝ) :
    bil (Hess (tensor f g) (join p q)) v v =
      g q * bil (Hess f p) (v ∘ inl) (v ∘ inl) +
      f p * bil (Hess g q) (v ∘ inr) (v ∘ inr) +
      2 * (((fun i => f (p + e i)) ⬝ᵥ (v ∘ inl)) *
           ((fun j => g (q + e j)) ⬝ᵥ (v ∘ inr))) := by
  let a := fun i : I => f (p + e i)
  let b := fun j : J => g (q + e j)
  let u := v ∘ inl
  let w := v ∘ inr
  have E1 (i : I) : Hess (tensor f g) (join p q) (inl i) ⬝ᵥ v =
      g q * (Hess f p i ⬝ᵥ u) + a i * (b ⬝ᵥ w) := by
    simp only [dotProduct,Fintype.sum_sum_type,Hess,jl,jr,tensor_join,mul_sum, u,w,
      Function.comp_apply,a,b]
    congr 1 <;> exact sum_congr rfl fun j _ => by ring
  have E2 (j : J) : Hess (tensor f g) (join p q) (inr j) ⬝ᵥ v =
      b j * (a ⬝ᵥ u) + f p * (Hess g q j ⬝ᵥ w) := by
    simp only [dotProduct,Fintype.sum_sum_type,Hess,jl,jr,tensor_join,mul_sum,u,w,
      Function.comp_apply,a,b]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  unfold bil
  rw [Fintype.sum_sum_type]
  simp only [E1,E2,mul_add,sum_add_distrib]
  have first : (∑ i, v (inl i) * (g q * (Hess f p i ⬝ᵥ u))) =
      g q * ∑ i, u i * (Hess f p i ⬝ᵥ u) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by simp [u,mul_left_comm]
  have second : (∑ j, v (inr j) * (f p * (Hess g q j ⬝ᵥ w))) =
      f p * ∑ j, w j * (Hess g q j ⬝ᵥ w) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [w,mul_left_comm]
  have third : (∑ i, v (inl i) * (a i * (b ⬝ᵥ w))) = (a ⬝ᵥ u) * (b ⬝ᵥ w) := by
    unfold dotProduct
    rw [sum_mul]; exact sum_congr rfl fun i _ => by simp only [u,Function.comp_apply]; ring
  have fourth : (∑ j, v (inr j) * (b j * (a ⬝ᵥ u))) = (b ⬝ᵥ w) * (a ⬝ᵥ u) := by
    unfold dotProduct
    rw [sum_mul]; exact sum_congr rfl fun j _ => by simp only [w,Function.comp_apply]; ring
  rw [first,second,third,fourth]
  dsimp only [u,w,a,b]
  ring

theorem DL.tensor_dl (hf : DL f) (hg : DL g) {d : ℕ} (h : Pure f d) : DL (tensor f g) where
  nn p := mul_nonneg (hf.nn _) (hg.nn _)
  ex := by
    intro p q hp hq i hi
    obtain ⟨a,b,rfl⟩ := join_surj p
    obtain ⟨c,z,rfl⟩ := join_surj q
    have parts (a b) (h : 0 < tensor f g (join a b)) : 0 < f a ∧ 0 < g b :=
      ⟨pos_of_mul_pos_left h (hg.nn b), pos_of_mul_pos_right h (hf.nn a)⟩
    obtain ⟨ha,hb⟩ := parts _ _ hp
    obtain ⟨hc,hz⟩ := parts _ _ hq
    cases i with
    | inl i =>
      obtain ⟨j,r,hj,he,hr⟩ := hf.ex ha hc i hi
      exact ⟨inl j,join r b,hj,by rw [jl,jl,he],mul_pos hr hb⟩
    | inr i =>
      obtain ⟨j,r,hj,he,hr⟩ := hg.ex hb hz i hi
      exact ⟨inr j,join a r,hj,by rw [jr,jr,he],mul_pos ha hr⟩
  sig p := by
    obtain ⟨a,b,rfl⟩ := join_surj p
    by_cases hz : mass a = d
    · have h1 (i) : f (a + e i) = 0 := by
        by_contra hn
        have := h _ hn; simp [hz] at this
      have h2 : Hess f a = 0 := by
        funext i j
        by_contra hn
        have hh := h (a + e i + e j) hn; simp [hz] at hh; omega
      obtain ⟨l,hl⟩ := hg.sig b
      refine ⟨Sum.elim (fun _ => 0) l, fun v hv => ?_⟩
      have he : l ⬝ᵥ (v ∘ inr) = 0 := by
        simpa [dotProduct,Fintype.sum_sum_type] using hv
      rw [bil_tensor,h2]
      simpa [bil,dotProduct,h1] using mul_nonpos_of_nonneg_of_nonpos (hf.nn a) (hl _ he)
    have h0 : f a = 0 := by by_contra hn; exact hz (h _ hn)
    by_cases hz1 : mass a + 1 = d
    · have h2 : Hess f a = 0 := by
        funext i j
        by_contra hn
        have hh := h (a + e i + e j) hn; simp [hz1] at hh
      refine ⟨Sum.elim (fun i => f (a + e i)) (fun _ => 0), fun v hv => ?_⟩
      have he : (fun i => f (a + e i)) ⬝ᵥ (v ∘ inl) = 0 := by
        simpa [dotProduct,Fintype.sum_sum_type] using hv
      rw [bil_tensor,h2,he]; simp [h0,bil]
    have h1 (i) : f (a + e i) = 0 := by
      by_contra hn
      have hh := h _ hn; rw [mass_inc] at hh; contradiction
    obtain ⟨l,hl⟩ := hf.sig a
    refine ⟨Sum.elim l (fun _ => 0), fun v hv => ?_⟩
    have he : l ⬝ᵥ (v ∘ inl) = 0 := by
      simpa [dotProduct,Fintype.sum_sum_type] using hv
    rw [bil_tensor]
    simpa [h0,dotProduct,h1] using mul_nonpos_of_nonneg_of_nonpos (hg.nn b) (hl _ he)

end TreeNarayana
