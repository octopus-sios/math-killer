import Conjectures.BalancedArrays.U24Pack
import Conjectures.BalancedArrays.U24Tail

/-! Kronecker evaluation for the Bernstein sign lists. Bound the total
absolute coefficient mass at every subtraction level, so the low digits
of a single integer evaluation recover the signed coefficients uniquely. -/
namespace BalancedArrays.U24.Low

def enc (b : ℤ) : Vec → ℤ
  | [] => 0
  | a::p => a + b*enc b p

def size : Vec → ℤ
  | [] => 0
  | a::p => |a|+size p

private theorem snn (p : Vec) : 0 ≤ size p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (abs_nonneg _) ih

private theorem ep (b : ℤ) (p q : Vec) : enc b (plus p q) = enc b p + enc b q := by
  induction p generalizing q with
  | nil => simp [plus,enc]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,enc]
    | cons c q => simp only [plus,enc,ih];ring

private theorem sp (p q : Vec) : size (plus p q) ≤ size p + size q := by
  induction p generalizing q with
  | nil => simp [plus,size]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,size]
    | cons c q => simp only [plus,size]; linarith [abs_add_le a c,ih q]

private theorem lp (p q : Vec) : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus]
    | cons c q => simp only [plus,List.length_cons,ih];omega

private theorem es (b k : ℤ) (p : Vec) : enc b (scale k p) = k*enc b p := by
  induction p with
  | nil => simp [enc,scale]
  | cons a p ih =>
    simp only [scale,List.map_cons,enc] at ih ⊢
    rw [ih]
    ring

private theorem ss (k : ℤ) (p : Vec) : size (scale k p) = |k| * size p := by
  induction p with
  | nil => simp [size,scale]
  | cons a p ih =>
    simp only [scale,List.map_cons,size,abs_mul] at ih ⊢
    rw [ih]
    ring

private theorem ls (k : ℤ) (p : Vec) : (scale k p).length = p.length := by simp [scale]

private theorem el (b c d : ℤ) (p : Vec) :
    enc b (lin c d p) = (c+d*b)*enc b p := by
  rw [lin,ep,es,enc,es]; ring

private theorem sl (c d : ℤ) (p : Vec) :
    size (lin c d p) ≤ (|c|+|d|)*size p := by
  rw [lin]
  apply (sp _ _).trans
  rw [size,ss,ss,abs_zero]; linarith

private theorem ll (c d : ℤ) (p : Vec) :
    (lin c d p).length = p.length+1 := by
  simp only [lin,lp,List.length_cons,ls];omega

set_option maxHeartbeats 800000 in
theorem encoded (c : Cell) (mode : Kind) (n : ℕ) :
    enc (base c) (sample c mode n) = code c mode n := by
  have H (k) :
      enc (base c) (num c mode n k).1 = sgn c * (raw c mode n (base c) false k).1 ∧
      enc (base c) (num c mode n k).2 = sgn c * (raw c mode n (base c) false k).2 := by
    induction k with
    | zero => simp [num,raw,enc]
    | succ k ih =>
      rw [num,raw]
      simp only [ep,el,es,ih.1,ih.2,Bool.false_eq_true,↓reduceIte]
      constructor <;> ring
  exact (H c.m).1

theorem estimate (c : Cell) (mode : Kind) (n : ℕ) :
    size (sample c mode n) ≤ (raw c mode n 1 true c.m).1 := by
  have hn (k : ℕ) : 0 ≤ data mode n k := by
    have H := (seq_tail mode n k).1
    unfold seq at H
    exact_mod_cast H
  have hs : |sgn c| = 1 := by unfold sgn; split <;> norm_num
  have H (k) :
      size (num c mode n k).1 ≤ (raw c mode n 1 true k).1 ∧
      size (num c mode n k).2 ≤ (raw c mode n 1 true k).2 := by
    induction k with
    | zero => simp [num,raw,size,abs_mul,hs,abs_of_nonneg (hn 0)]
    | succ k ih =>
      let d := (16*((n:ℤ)+1)-c.s)^4
      let g := (c.l:ℤ)^4+(c.u:ℤ)^4
      let q := lin (-((c.l:ℤ)^4)) (-((c.u:ℤ)^4)) (num c mode n k).2
      have hq : size q ≤ g*(raw c mode n 1 true k).2 := by
        apply le_trans (sl _ _ _)
        simp only [abs_neg,abs_of_nonneg (show 0 ≤ (c.l:ℤ)^4 by positivity),
          abs_of_nonneg (show 0 ≤ (c.u:ℤ)^4 by positivity)]
        exact mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ g by unfold g; positivity)
      rw [num,raw]
      simp only [↓reduceIte,mul_one]
      refine ⟨?_,hq⟩
      apply (sp _ _).trans
      rw [ss,abs_of_nonneg (hn _)]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hq (hn _))
      apply le_trans (sl _ _ _)
      change (|d|+|d|)*_ ≤ (1+1)*d*_
      rw [abs_of_nonneg (show 0 ≤ d by unfold d;positivity),show (1+1)*d=d+d by ring]
      exact mul_le_mul_of_nonneg_left ih.1 (by unfold d;positivity)
  exact (H c.m).1

private theorem sample_len (c : Cell) (mode : Kind) (n : ℕ) :
    (sample c mode n).length = c.m+1 := by
  have H (k) : (num c mode n k).1.length = k+1 ∧ (num c mode n k).2.length = k+1 := by
    induction k with
    | zero => simp [num]
    | succ k ih =>
      rw [num]
      simp only [lp,ll,ls,ih.1,ih.2,max_self,and_self]
  exact (H c.m).1

private theorem digit {a b d : ℤ} (ha : 2*|a| < b)
    (hx : 2*((a+b*d)%b) < b) : 0 ≤ a ∧ (a+b*d)%b = a ∧ (a+b*d)/b = d := by
  have hb : 0 < b := by linarith [abs_nonneg a]
  have h₁ := le_abs_self a
  have h₂ := neg_le_abs a
  have he : (a+b*d)%b = a := by
    rw [Int.add_mul_emod_self_left]
    have hn : 0 ≤ a := by
      by_contra! h
      rw [Int.add_mul_emod_self_left] at hx
      have hh := Int.emod_eq_of_lt (by omega : 0 ≤ a+b) (by omega : a+b < b)
      rw [show a+b=a+b*1 by ring,Int.add_mul_emod_self_left] at hh
      omega
    exact Int.emod_eq_of_lt hn (by omega)
  have he' := Int.emod_add_mul_ediv (a+b*d) b
  rw [he] at he'
  exact ⟨he ▸ Int.emod_nonneg (a+b*d) hb.ne',he,mul_left_cancel₀ hb.ne' (by linarith)⟩

private theorem unsigned_ok {m : ℕ} {p : Vec} {b : ℤ} (hl : p.length ≤ m)
    (hb : 2*size p < b) (h : unsigned b m (enc b p) = true) :
    (p.all fun x => 0 ≤ x) = true := by
  induction p generalizing m with
  | nil => rfl
  | cons a p ih =>
    cases m with
    | zero => simp at hl
    | succ m =>
      rw [unsigned,Bool.and_eq_true,decide_eq_true_eq,enc] at h
      rw [size] at hb
      obtain ⟨ha,_,hd⟩ := digit (by linarith [snn p]) h.1
      rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨ha,ih (by simpa using hl) (by linarith [abs_nonneg a]) (hd ▸ h.2)⟩

set_option maxHeartbeats 800000 in
private theorem unpack (c : Cell) (w : List Vec) (k : ℕ)
    (h : ok c k (w.map (enc (base c))) = true)
    (hB : ∀ p ∈ w, p.length ≤ c.m+1 ∧ size p*2^(k+1) < base c) :
    check k w = true := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [ok] at h
    | cons p ps =>
      have hp := hB p (by simp)
      rw [check]
      exact unsigned_ok hp.1 (by simpa [mul_comm] using hp.2) h
  | succ k ih =>
    cases w with
    | nil => simp [ok] at h
    | cons p ps =>
      rw [List.map_cons,ok,Bool.and_eq_true] at h
      rw [check,Bool.and_eq_true]
      have hp := hB p (by simp)
      have hm (w : List Vec) : (differences w).map (enc (base c)) =
          down (w.map (enc (base c))) := by
        induction w with
        | nil => rfl
        | cons a w ih' =>
          cases w with
          | nil => rfl
          | cons b w =>
            rw [differences,List.map_cons,sub,ep,es,ih']
            simp only [List.map_cons,down,neg_one_mul,sub_eq_add_neg]
      have ha : 2 ≤ (2:ℤ)^(k+1+1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (by omega : 1 ≤ k+1+1)
      refine ⟨unsigned_ok hp.1 (by linarith [hp.2,mul_le_mul_of_nonneg_left ha (snn p)]) h.1,
        ih _ (by rw [hm,List.map_cons];exact h.2) ?_⟩
      clear hp h
      induction ps generalizing p with
      | nil => simp [differences]
      | cons q ps ih' =>
        rw [differences]
        intro v hv
        rcases List.mem_cons.mp hv with rfl|h'
        · have hp := hB p (by simp)
          have hq := hB q (by simp)
          rw [sub,lp,ls]
          refine ⟨max_le hq.1 hp.1,?_⟩
          have H := sp q (scale (-1) p)
          rw [ss,abs_neg,abs_one,one_mul] at H
          rw [pow_succ (2:ℤ) (k+1)] at hp hq
          linarith [hp.2,hq.2,mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ (2:ℤ)^(k+1))]
        exact ih' q (fun r hr => hB r (List.mem_cons_of_mem p hr)) v h'

theorem packed_ok {c : Cell} {mode : Kind} (h : packed c mode = true) :
    cert c mode = true := by
  unfold packed at h
  dsimp only at h
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  let ns := (List.range (4*c.m+1)).map fun i => 80+i
  have H (n : ℕ) (hn : n ∈ ns) :
      size (sample c mode n)*2^(4*c.m+1) < base c := by
    have HB := List.all_eq_true.mp h.1.1 n hn
    rw [bounded,decide_eq_true_eq] at HB
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (estimate _ _ _) (by positivity)) HB
  have he : (ns.map (sample c mode)).map (enc (base c)) = ns.map (code c mode) := by
    simp [List.map_map,Function.comp_def,encoded]
  have G := unpack c (ns.map (sample c mode)) (4*c.m) (by rw [he];exact h.2) (by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
    exact ⟨(sample_len _ _ _).le,H n hn⟩)
  rw [cert,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,by simpa only [ns,List.map_map,Function.comp_def] using G⟩
  have hn : 80 ∈ ns := by
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
  have HH := H 80 hn
  have hh := h.1.2
  rw [← encoded] at hh
  have ha : 2 ≤ (2:ℤ)^(4*c.m+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (by omega : 1 ≤ 4*c.m+1)
  have hp := mul_le_mul_of_nonneg_left ha (snn (sample c mode 80))
  have hg : (sample c mode 80).all (fun a => 0 ≤ a) = true := by
    simp only [ns,List.range_succ_eq_map,List.map_cons,add_zero] at G
    generalize (4*c.m) = k at G
    cases k <;> simp only [check,Bool.and_eq_true] at G
    · exact G
    exact G.1
  generalize sample c mode 80 = xs at *
  cases xs with
  | nil => simp [enc] at hh
  | cons a p =>
    rw [size] at hp HH
    rw [enc,Int.add_mul_emod_self_left] at hh
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hg
    rw [Int.emod_eq_of_lt hg.1 (by linarith [snn p,abs_nonneg a,le_abs_self a])] at hh
    exact hh

end BalancedArrays.U24.Low
