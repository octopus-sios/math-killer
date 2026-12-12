import Conjectures.StanleyJackRegular
import Conjectures.StanleyJackSmall

/-! Multiplicity via the Schur specialization of monic structure constants.
The specialized rational function and the regularity witness use the
actual scalar, not a path count declared to be the multiplicity. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

namespace AtOne

variable {C : Finset ℕ} {h : ℕ → ℕ} {x : ℕ → Q}

theorem span (h : ℕ → ℕ) (c : ℕ) : AtOne (spanQ h c) (h c) := by
  simpa only [spanQ,sub_self,zero_add] using (alpha.sub one).add (nat (h c))

theorem gap {c d : ℕ} (hs : Separated C h x) (hc : c ∈ C) (hd : d ∈ C)
    (hlt : d < c) : ∃ y : ℚ, AtOne (x c-x d) y ∧ (h d:ℚ) < y := by
  obtain ⟨i,j,he⟩ := hs.2 _ hc _ hd hlt
  rw [he]
  refine ⟨_,(one.add (linear i j)).add (span h d),?_⟩
  have hn : (0:ℚ) < 1+((i:ℚ)+j) := by positivity
  exact lt_add_of_pos_left _ hn

theorem single {c : ℕ} (hs : Separated C h x) (hc : c ∈ C) : AtOne (pathT C h x c) 1 := by
  have ht : (h c:ℚ) ≠ 0 := by exact_mod_cast (hs.1 _ hc).ne'
  have ha := (nat (h c)).div (span h c) ht
  rw [div_self ht] at ha
  have hb : AtOne (∏ d ∈ C.erase c, Three.interaction (α-1) (h d) (spanQ h d) (x c-x d)) 1 := by
    refine all_one fun d hd => ?_
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have H : ∃ y : ℚ, AtOne (x c-x d) y ∧ y ≠ 0 ∧ y-(h d:ℚ) ≠ 0 := by
      have hh : (0:ℚ) ≤ h d := Nat.cast_nonneg _
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨y,hy,he⟩ := gap hs hc hd hlt
        exact ⟨y,hy,(hh.trans_lt he).ne',sub_ne_zero.mpr he.ne'⟩
      · obtain ⟨y,hy,he⟩ := gap hs hd hc hlt
        have hn : -y < 0 := neg_neg_of_pos ((Nat.cast_nonneg _).trans_lt he)
        rw [← neg_sub]
        exact ⟨_,hy.neg,hn.ne,sub_ne_zero.mpr (hn.trans_le hh).ne⟩
    obtain ⟨y,hy,hn,hm⟩ := H
    have hh := ((hy.sub (nat (h d))).mul (hy.sub (alpha.sub one))).div
      (hy.mul (hy.sub (span h d))) (mul_ne_zero hn hm)
    rw [sub_self,sub_zero,mul_comm (y-(h d:ℚ)),div_self (mul_ne_zero hn hm)] at hh
    exact hh
  simpa only [one_mul,pathT] using ha.mul hb

theorem paths (hs : Separated C h x) :
    AtOne (∑ c ∈ C, pathT C h x c) C.card := by
  simpa using sum (s := C) (g := fun _ => 1) (fun _ hc => single hs hc)

end AtOne

/-- Coefficient in the *monic* basis, before specializing at one.
Divide by H of each input and H′ of the output. -/
def monicCoefficient (r n : ℕ) (p q : Rows N) :=
  coefficient r n p q / ((Nat.factorial r:Q) * (α+r+1) * H p * H' q)

theorem schur_vertical (r n : ℕ) {p : Rows N} (s : Finset (Fin N))
    (hp : p ∈ shapes N n) (hq : addBoxes p s ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) :
    AtOne (monicCoefficient r n p (addBoxes p s)) (((s.image p).card:ℚ)-1) := by
  have B : Band p s := ⟨(mem_shapes.mp hp).1,(mem_shapes.mp hq).1⟩
  have hs : s.card = r+2 := by
    have := boxes_add p s
    have := (mem_shapes.mp hp).2
    have := (mem_shapes.mp hq).2
    omega
  let T := ∑ c ∈ s.image p, pathT (s.image p) (height p s) (anchor p s) c
  have he : monicCoefficient r n p (addBoxes p s) =
      U p s * α * (T - (r+2)/(α+r+1)) := by
    have ha := H_ne p
    have hb := H'_ne (addBoxes p s)
    have hc : α+r+1 ≠ 0 := by simpa [add_assoc] using alpha_generic.ne_neg (r+1)
    have hd : (Nat.factorial r:Q) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    rw [monicCoefficient,coefficient,near_pieri _ _ hp hq hn,
      strip_formula p B.old s (r+1) hs,strip_add p s _ hs,B.grouped]
    unfold T
    field_simp
  rw [he]
  have hc : (1:ℚ)+r+1 ≠ 0 := by positivity
  have ht := (AtOne.nat (r+2)).div ((AtOne.alpha.add (AtOne.nat r)).add AtOne.one) hc
  rw [show ((↑(r+2:ℕ)):ℚ) = 1+r+1 by push_cast; ring,div_self hc] at ht
  simp only [Nat.cast_add,Nat.cast_ofNat] at ht
  simpa only [one_mul] using
    ((AtOne.up B).mul AtOne.alpha).mul ((AtOne.paths B.separated).sub ht)

theorem lr_bound (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) {m : ℚ}
    (hlr : AtOne (monicCoefficient r n p q) m) (hm : m ≤ 3) :
    ∀ s, addBoxes p s = q → (s.image p).card ≤ 4 := by
  rintro s rfl
  rw [hlr.unique (schur_vertical _ _ _ hp hq hn)] at hm
  have ht := sub_le_iff_le_add.mp hm
  norm_num at ht
  exact_mod_cast ht

end
end StanleyJackNearPieri.Exchange
