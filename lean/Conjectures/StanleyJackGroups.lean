import Conjectures.StanleyJackBands

/-! From the sum over all selected rows to one rational term per group. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def sequenceF (x : Q) (n : ℕ) :=
  ∏ i ∈ range n, f α (α-1) (x-i)

private theorem cancel_run (x y : Q) (hy : y ≠ 0) (hz : y-α ≠ 0) (hw : y-(α-1) ≠ 0) :
    y*(x-(α-1))/(x*(y-(α-1))) * f α (α-1) y =
      (y-1)*(x-(α-1))/(x*(y-α)) := by
  -- The factor cancelled at the internal boundary is y-(α-1).
  unfold f
  have he : 1 + (α-1)/(y*(y-α)) = (y-1)*(y-(α-1))/(y*(y-α)) := by
    field_simp
    ring
  rw [he]
  rw [div_mul_div_comm]
  rw [show y*(x-(α-1))*((y-1)*(y-(α-1))) = (y-1)*(x-(α-1))*(y*(y-(α-1))) by ring,
    show x*(y-(α-1))*(y*(y-α)) = x*(y-α)*(y*(y-(α-1))) by ring,
    mul_div_mul_right _ _ (mul_ne_zero hy hw)]

private theorem sequence_succ (x : Q) (n : ℕ)
    (h : ∀ i : ℕ, i ≤ n → x-i ≠ 0 ∧ x-i-α ≠ 0) :
    sequenceF x (n+1) =
      (x-(n+1))*(x-(α-1))/(x*(x-n-α)) := by
  induction n with
  | zero =>
    have ht : x ≠ 0 ∧ x-α ≠ 0 := by simpa using h 0 le_rfl
    simp only [sequenceF, range_one,prod_singleton,Nat.cast_zero,sub_zero,zero_add,f]
    have h₁ := ht.1
    have h₂ := ht.2
    field_simp
    ring
  | succ n ih =>
    rw [sequenceF,prod_range_succ,← sequenceF,ih fun i hi => h i (by omega)]
    obtain ⟨hy,hz⟩ := h (n+1) le_rfl
    have hw := (h n (by omega)).2
    push_cast at hy hz ⊢
    rw [show x-n-α = x-(n+1)-(α-1) by ring] at hw ⊢
    rw [show x-((n:Q)+1+1) = x-(n+1)-1 by ring]
    exact cancel_run _ _ hy hz hw

theorem sequence_self (n : ℕ) :
    sequenceF 0 (n+1) = α*(((n:Q)+1)/(α-1+(n+1))) := by
  unfold sequenceF
  rw [prod_range_succ']
  simp only [Nat.cast_zero,sub_zero,show f α (α-1) 0 = 1 by simp [f],mul_one]
  change (∏ i ∈ range n, f α (α-1) (0-((i+1:ℕ):Q))) = _
  cases n with
  | zero => simp [show α-1+1 = α by ring,div_eq_mul_inv,alpha_generic.nonzero]
  | succ n =>
    have hh (i : ℕ) (_hi : i ≤ n) : (-1:Q)-i ≠ 0 ∧ -1-i-α ≠ 0 := by
      have hw : (i:Q)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      have hv := alpha_generic.ne_neg (i+1)
      push_cast at hv
      rw [show (-1:Q)-i = -((i:Q)+1) by ring,
        show -((i:Q)+1)-α = -(α+(i+1)) by ring]
      exact ⟨neg_ne_zero.mpr hw,neg_ne_zero.mpr hv⟩
    simp_rw [Nat.cast_succ,show ∀ i : Q, 0-(i+1) = -1-i from fun i => by ring]
    rw [← sequenceF,sequence_succ _ _ hh]
    rw [show (-1:Q)*(-1-n-α) = α-1+(n+1+1) by ring]
    ring

def pathT (C : Finset ℕ) (h : ℕ → ℕ) (x : ℕ → Q) (c : ℕ) :=
  (h c:Q)/spanQ h c * ∏ d ∈ C.erase c,
    Three.interaction (α-1) (h d) (spanQ h d) (x c-x d)

variable {p : Rows N} {s : Finset (Fin N)} (B : Band p s)
include B

private theorem slot {d : ℕ} (j : Fin N) (hj : j ∈ s) (he : p j = d) :
    pos p j = anchor p s d + ((j.val-start p s d:ℕ):Q) := by
  unfold pos anchor lin
  rw [he,Nat.cast_sub ((B.bounds j d).mp ⟨hj,he⟩).1]
  ring

private theorem run_block (t : Fin N) (d : ℕ) (hd : d ∈ s.image p) :
    (∏ j ∈ s.filter (fun j => p j = d), interact (pos p) t j) =
    sequenceF (pos p t-anchor p s d) (height p s d) := by
  refine prod_bij (fun j _ => j.val-start p s d) ?_ ?_ ?_ ?_
  · intro j hj
    have := (B.bounds j d).mp (mem_filter.mp hj)
    rw [mem_range,height]
    omega
  · intro i hi j hj he
    have := (B.bounds i d).mp (mem_filter.mp hi)
    have := (B.bounds j d).mp (mem_filter.mp hj)
    omega
  · intro k hk
    obtain ⟨i,hi,he,ht⟩ := B.index hd k (mem_range.mp hk)
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩,by omega⟩
  · intro j hj
    obtain ⟨hs,he⟩ := mem_filter.mp hj
    unfold interact
    rw [slot B j hs he,sub_add_eq_sub_sub]

private theorem other_run (t : Fin N) (d : ℕ) (hd : d ∈ s.image p) (hne : d ≠ p t) :
    sequenceF (pos p t-anchor p s d) (height p s d) =
      Three.interaction (α-1) (height p s d) (spanQ (height p s) d)
        (pos p t-anchor p s d) := by
  let x := pos p t-anchor p s d
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (B.separated.1 d hd).ne'
  have ha (i : ℕ) (hi : i ≤ n) : x-i ≠ 0 ∧ x-i-α ≠ 0 := by
    obtain ⟨j,hj,hp,hk⟩ := B.index hd i (by omega)
    have he := slot B j hj hp
    rw [hk,Nat.add_sub_cancel_left] at he
    have h₁ : pos p t ≠ pos p j := fun hh => hne (hp.symm.trans (congrArg p (pos_inj p hh).symm))
    have h₂ : pos p t ≠ pos p j + α :=
      (pos_clean p univ).1 _ (mem_image_of_mem _ (mem_univ t)) _ (mem_image_of_mem _ (mem_univ j))
    rw [show x-i = pos p t-pos p j by unfold x; rw [he]; ring,sub_right_comm]
    exact ⟨sub_ne_zero.mpr h₁,sub_ne_zero.mpr fun h => h₂ (sub_eq_iff_eq_add.mp h)⟩
  unfold Three.interaction spanQ
  rw [hn,sequence_succ _ _ ha]
  push_cast
  ring

theorem Band.last_box (t : Fin N) (ht : t ∈ s) (he : t.val = start p s (p t)) :
    ratioTerm (pos p) s t =
      α*pathT (s.image p) (height p s) (anchor p s) (p t) := by
  have hx : pos p t = anchor p s (p t) := by rw [pos,he]; rfl
  have hc := mem_image_of_mem p ht
  have h₀ : interact (pos p) t t = 1 := by simp [interact,f]
  have hw := mul_prod_erase s (interact (pos p) t) ht
  rw [h₀,one_mul] at hw
  rw [ratioTerm,hw,← prod_fiberwise_of_maps_to (t := s.image p)
    (fun i hi => mem_image_of_mem p hi)]
  rw [← mul_prod_erase _ _ hc,run_block B _ _ hc,hx,sub_self,pathT,← mul_assoc]
  congr 1
  · unfold spanQ
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (B.separated.1 _ hc).ne'
    rw [hn,sequence_self,Nat.cast_succ]
  · refine prod_congr rfl fun d hd => ?_
    obtain ⟨hd',hd⟩ := mem_erase.mp hd
    rw [run_block B _ _ hd,other_run B _ _ hd hd',hx]

theorem Band.grouped :
    ∑ t ∈ s, ratioTerm (pos p) s t =
      α * ∑ c ∈ s.image p, pathT (s.image p) (height p s) (anchor p s) c := by
  rw [← sum_fiberwise_of_maps_to (t := s.image p) (fun i hi => mem_image_of_mem p hi),mul_sum]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨t,ht,he,hv⟩ := B.index hc 0 (B.separated.1 c hc)
  rw [sum_eq_single_of_mem t (mem_filter.mpr ⟨ht,he⟩)]
  · rw [B.last_box t ht (by rw [he]; omega),he]
  intro j hj hne
  have hb := (B.bounds j c).mp (mem_filter.mp hj)
  obtain ⟨k,hk,hp,hh⟩ := B.index hc (j.val-start p s c-1) (by unfold height; omega)
  apply prod_eq_zero (mem_erase.mpr ⟨show k ≠ j by omega,hk⟩)
  have hy : j.val = k.val+1 := by omega
  rw [interact,show pos p j-pos p k = 1 by
    simp [pos,lin,hp,(mem_filter.mp hj).2,hy],f_one α alpha_generic]

end
end StanleyJackNearPieri.Exchange
