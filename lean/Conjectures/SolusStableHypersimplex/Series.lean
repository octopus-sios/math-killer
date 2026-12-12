import Conjectures.SolusStableHypersimplex.Lists
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
Numerator extraction for the sorted token counts, including the disjoint
antipodal endpoint where the number of denominator factors drops to r.
-/
noncomputable section
namespace SolusStableHypersimplex.Transfer

open PowerSeries Finset
variable {n r t d : ℕ}

theorem empty (n r : ℕ) (s : Bool) : (tokens n r 0 s).card = 1 := by
  have e : tokens n r 0 s = {fun _ => 0} := by
    ext y
    rw [mem_tokens,mem_singleton]
    constructor
    · exact fun h => funext fun a => h.pad _ (by omega)
    · rintro rfl; constructor <;> simp [rising]
  rw [e,card_singleton]

private theorem anti {y : Seq} (h : Sorted (2*r) r t false y) (i : ℕ) (hi : i<t) :
    y (i+t) = y i + r ∧ y i < r := by
  have a := h.sep _ hi
  have b := h.bd (i+t) (by omega)
  omega

private theorem anti_count (r t : ℕ) :
    (tokens (2*r) r t false).card = (r+t-1).choose t := by
  have e : ((range r).sym t).card = (r+t-1).choose t := by
    have H : (univ : Finset (Fin r)).map Fin.valEmbedding = range r := by
      ext a
      rw [mem_map,mem_range]
      constructor
      · rintro ⟨i,_,rfl⟩; exact i.isLt
      · intro ha; exact ⟨⟨a,ha⟩,mem_univ _,rfl⟩
    rw [← H,sym_map,card_map,sym_univ,card_univ,Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [← e]
  apply card_bij (fun y _ => Sym.mk (bag t y) bag_card)
  · intro y hy
    apply mem_sym_iff.mpr
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_bag.mp (show a∈bag t y from ha)
    exact mem_range.mpr (anti (mem_tokens.mp hy) i hi).2
  · intro y hy z hz eq
    have h := mem_tokens.mp hy
    have g := mem_tokens.mp hz
    have e : bag t y = bag t z := congrArg (fun x : Sym ℕ t => x.val) eq
    have H := same (s:=false) (m:=t) (y:=y) (z:=z) (fun _ hl => h.rise _ (by omega))
      (fun _ hl => g.rise _ (by omega)) e
    funext l
    by_cases b : l<t
    · exact H _ b
    by_cases a : l<2*t
    · obtain ⟨i,hi,rfl⟩ : ∃ i, i<t ∧ l=i+t := ⟨l-t,by omega,by omega⟩
      rw [(anti h i hi).1,(anti g i hi).1,H _ hi]
    rw [h.pad _ (by omega),g.pad _ (by omega)]
  · intro p hp
    obtain ⟨x,h,_,e⟩ := enumerate p.val p.property
    have b (i : ℕ) (hi : i<t) : x i < r := by
      apply mem_range.mp
      apply (mem_sym_iff.mp hp)
      change x i ∈ p.val
      rw [← e]
      exact mem_bag.mpr ⟨i,hi,rfl⟩
    let y : Seq := fun i => if i<t then x i else if i<2*t then x (i-t)+r else 0
    have a (i : ℕ) (hi : i<t) : y i = x i := by simp [y,hi]
    have c (i : ℕ) (hi : i<t) : y (i+t) = x i + r := by
      simp [y,show ¬i+t<t by omega,show i+t<2*t by omega]
    refine ⟨y,mem_tokens.mpr ?_,Sym.ext ?_⟩
    · constructor
      · intro i hi
        by_cases H : i<t
        · rw [a i H]; have := b i H; omega
        obtain ⟨l,hl,rfl⟩ : ∃ l, l<t ∧ i=l+t := ⟨i-t,by omega,by omega⟩
        rw [c l hl]; have := b _ hl; omega
      · intro i hi
        simp [y,show ¬i<t by omega,not_lt.mpr hi]
      · intro i hi
        change y i ≤ y (i+1)
        rcases lt_trichotomy (i+1) t with H|H|H
        · rw [a i (by omega),a _ H]; exact h i (by omega)
        · rw [a i (by omega),show i+1=0+t by omega,c 0 (by omega)]
          have := b i (by omega); omega
        obtain ⟨l,hl,rfl⟩ : ∃ l, l<t-1 ∧ i=l+t := ⟨i-t,by omega,by omega⟩
        rw [c l (by omega),show l+t+1=l+1+t by omega,c _ (by omega)]
        exact Nat.add_le_add_right (h l hl) _
      · intro i hi
        rw [a i hi,c i hi]; simp [δ]; omega
    · change bag t y = p.val
      rw [← e]
      exact Multiset.map_congr rfl fun i hi => a i (Multiset.mem_range.mp hi)

def series (n r : ℕ) (s : Bool) : ℤ⟦X⟧ := mk fun t => (tokens n r t s).card

private theorem doubled (hn : n=2*r+d) (hr : 0<r) (hd : 0<d) (s : Bool) :
    2 * series n r s = F d n s := by
  apply PowerSeries.ext
  rintro (_|k)
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [zeroth hd (by omega) (by omega)]
    simp only [series,coeff_ofNat_mul,coeff_mk,empty,Nat.cast_one,mul_one]
  · rw [positive_coeff hd,← marked hn]
    simp only [series,coeff_ofNat_mul,coeff_mk]

private theorem endpoint (r : ℕ) (hr : 0<r) :
    (1-X)^r * series (2*r) r false = series (2*r) r true := by
  have B : series (2*r) r true = 1 := by
    apply PowerSeries.ext
    intro t
    rw [series,coeff_mk,coeff_one]
    split
    next ht => simp [ht,empty]
    next ht =>
      have e : tokens (2*r) r t true = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        have h := (mem_tokens.mp hy).sep 0 (by omega)
        change y 0+r+1 ≤ y (0+t) ∧ y (0+t)+r+1 ≤ y 0+2*r at h
        omega
      simp [e]
  rw [B,mul_comm]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have e : series (2*(m+1)) (m+1) false =
      (mk fun t => ↑((m+t).choose m) : ℤ⟦X⟧) := by
    apply PowerSeries.ext
    intro t
    rw [series,coeff_mk,coeff_mk,anti_count,show m+1+t-1=m+t by omega,Nat.choose_symm_add]
  rw [e,mk_add_choose_mul_one_sub_pow_eq_one]

theorem numerator (hr : 0<r) (hn : 2*r ≤ n) :
    (1-X)^(if n=2*r then r else n) * series n r false = series n r true := by
  split
  next e => subst n; exact endpoint r hr
  next ne =>
    let d := n-2*r
    have hd : 0<d := by unfold d; omega
    have e : n=2*r+d := by unfold d; omega
    apply mul_left_cancel₀ (by
      intro h; rw [one_add_one_eq_two.symm] at h
      have := congrArg (constantCoeff (R:=ℤ)) h; rw [map_add,map_one,map_zero] at this; norm_num at this : (2 : ℤ⟦X⟧) ≠ 0)
    rw [mul_left_comm,doubled e hr hd,doubled e hr hd,transform hd (by omega)]

end SolusStableHypersimplex.Transfer
