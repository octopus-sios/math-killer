import Conjectures.KashimaOzekiKtreeOddColoring.Rules

namespace KashimaOzekiKtreeOddColoring.Check

variable {k i j l : ℕ} {S : Words}

def At (k j : ℕ) (S : Words) := clearAll k k (prod S [0,delta k j])

def sweep (k : ℕ) (S : Words) :=
  (List.range k).all fun j => At k j S ||
    (List.range k).all fun l => j == l || At k l S

def Geometry (k : ℕ) : Prop := k ≤ 5 ∧
  ∀ i j : Fin k, i ≠ j →
    let d := delta k j
    let e := liftPal (Equiv.swap (slot i) (hub k))
    read d k = e (read d i) ∧ (∀ t : Fin k, t ≠ i → read d t = e (read d t)) ∧
    read (k := k) d i ≠ 0 ∧
      ∀ l : Fin k, l ≠ i → l ≠ j → read (k := k) d i ≠ read (delta k l) i

theorem pair_drop (g : Geometry k) (s : At k j S) (hi : i < k) (hj : j < k) (ij : i ≠ j)
    (b : ℕ → Mask k) :
    ∃ x ∈ band k i S, ∃ d ∈ [0,delta k j],
      ∀ t < k+1, t ≠ i → b t + read (x ^^^ d) t ≠ 0 := by
  let a : Fin k := ⟨i,hi⟩
  let e := liftPal (Equiv.swap (slot a) (hub k))
  obtain ⟨dc,dt,_⟩ := g.2 a ⟨j,hj⟩ (fun h => ij (congrArg Fin.val h))
  obtain ⟨y,hy,hb⟩ := clear_ok s (fun t => e.symm (b (if t = i then k else t)))
  obtain ⟨x,hx,d,hd,rfl⟩ := mem_prod.mp hy
  refine ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,d,hd,?_⟩
  have H (t : Fin k) : b (if t.val = i then k else t.val) + e (read x t) + e (read d t) ≠ 0 := by
    have m := (map_ne_zero_iff e e.injective).mpr (hb _ t.isLt)
    rwa [read_xor, map_add,map_add,AddEquiv.apply_symm_apply,← add_assoc] at m
  intro t ht ne
  rw [read_xor,← add_assoc]
  obtain ⟨c,r⟩ := lift_read g.1 x a
  by_cases tk : t = k
  · subst t
    rw [c]
    have h : read d k = e (read d a) := by
      rcases List.mem_cons.mp hd with rfl|hd'
      · simp [read_zero]
      rw [List.mem_singleton.mp hd']; exact dc
    rw [h]; simpa [a] using! H a
  let w : Fin k := ⟨t,by omega⟩
  have wa : w ≠ a := fun h => ne (congrArg Fin.val h)
  rw [r w]
  have h : read d t = e (read d w) := by
    rcases List.mem_cons.mp hd with rfl|hd'
    · simp [read_zero]
    rw [List.mem_singleton.mp hd']; exact dt w wa
  rw [h]
  simpa [wa,show w.val ≠ i from ne] using! H w

theorem use_pivot (g : Geometry k) (s : At k j S)
    (hi : i < k) (hj : j < k) (hl : l < k) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    Free k (k+1) (prod (band k i S) (prod [0,delta k j] [0,delta k l])) := by
  intro b
  let a : Fin k := ⟨i,hi⟩
  let u : Fin k := ⟨j,hj⟩
  let v : Fin k := ⟨l,hl⟩
  have hju : a ≠ u := fun h => ij (congrArg Fin.val h)
  have hlv : a ≠ v := fun h => il (congrArg Fin.val h)
  have hjv : u ≠ v := fun h => jl (congrArg Fin.val h)
  let J := read (k := k) (delta k j) i
  let L := read (k := k) (delta k l) i
  have nl : L ≠ 0 := (g.2 a v hlv).2.2.1
  have diff : L ≠ J := (g.2 a v hlv).2.2.2 u hju.symm hjv
  have pick : ∃ w ∈ [0,delta k l], ∀ d ∈ [0,delta k j],
      b i + read w i + read d i ≠ 0 := by
    by_cases h : b i = 0 ∨ b i = J
    · refine ⟨delta k l,by simp,fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl|h'
      · rw [read_zero,add_zero,no_pair]
        exact h.elim (fun h => h.symm ▸ nl) (fun h => h.symm ▸ diff)
      rw [List.mem_singleton.mp h',add_right_comm,no_pair]
      rcases h with hz|hh
      · rw [hz,zero_add]; exact diff
      rw [hh]
      have h0 : J + J = 0 := by ext a; simp [← two_mul,show (2 : ZMod 2) = 0 by decide]
      change L ≠ J + J
      rwa [h0]
    refine ⟨0,by simp,fun d hd => ?_⟩
    rw [read_zero,add_zero,no_pair]
    rcases List.mem_cons.mp hd with rfl|h'
    · rw [read_zero]; exact fun e => h (.inl e.symm)
    rw [List.mem_singleton.mp h']; exact fun e => h (.inr e.symm)
  obtain ⟨w,hw,hgood⟩ := pick
  obtain ⟨x,hx,d,hd,h⟩ := pair_drop g s hi hj ij (fun t => b t + read w t)
  refine ⟨_,mem_prod.mpr ⟨x,hx,_,mem_prod.mpr ⟨d,hd,w,hw,rfl⟩,rfl⟩,fun t ht => ?_⟩
  rw [← Nat.xor_assoc,read_xor,← add_assoc,add_right_comm]
  by_cases ti : t = i
  · subst t
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    rw [read_xor,(lift_read g.1 y a).2 a]
    simp only [↓reduceIte,zero_add]
    exact hgood d hd
  exact h _ ht ti

theorem sweep_ok (g : Geometry k) (h : sweep k S) : TestsThree k S := by
  intro i j l hi hj hl ij il jl
  have t := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true] at t
  rcases t with t|t
  · exact use_pivot g t hi hj hl ij il jl
  have tl := List.all_eq_true.mp t l (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true,beq_iff_eq,jl,false_or] at tl
  intro b
  obtain ⟨x,hx,hb⟩ := use_pivot g tl hi hl hj il ij jl.symm b
  exact ⟨x,prod_mono prod_comm_sub hx,hb⟩

set_option maxHeartbeats 0 in
theorem geo4 : Geometry 4 := by unfold Geometry; decide +kernel

set_option maxHeartbeats 0 in
theorem geo5 : Geometry 5 := by unfold Geometry; decide +kernel

def trySweep (k : ℕ) (S : Words) := sweep k S || three k S

theorem trySweep_ok (h : Geometry k) (t : trySweep k S) : TestsThree k S := by
  simp only [trySweep,Bool.or_eq_true] at t
  exact t.elim (sweep_ok h) three_ok

end KashimaOzekiKtreeOddColoring.Check
