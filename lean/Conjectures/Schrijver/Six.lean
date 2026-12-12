import Conjectures.Schrijver.Four

namespace SchrijverEulerianOrientations
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V}
  {s : Finset V} {w : V}

namespace System

variable {C U : Type*} [Fintype C] [Nonempty C] {S : System C U} {u : V → U}

theorem tight (hu : S.Valid G s u) (hw : w ∈ s)
    (hmax : ∀ i ∈ s, G.deg s i ≤ G.deg s w)
    (hpos : ∀ i ∈ s, 0 < S.cost G s u i)
    (he : S.Z G s u = S.budget G s u) :
    (∀ i ∈ G.N s w, ∑ x, S.val (u w) x *
        S.price (G.deg s i - 1) (S.fixAt (u i) x) ^ G.deg s w =
          S.cost G s u w * S.cost G s u i ^ G.deg s w) ∧
    ∀ x, 0 < S.val (u w) x →
      S.Z G (s.erase w) (S.next G u w x) = S.budget G (s.erase w) (S.next G u w x) := by
  have ha (x) (_ : x ∈ univ) := mul_le_mul_of_nonneg_left (bound (hu.next hw x))
    (S.nonneg (u w) x)
  obtain ⟨hl,ht⟩ := step hu hw hmax hpos
  rw [← he, recur hw] at hl ht
  exact ⟨ht (le_antisymm hl (sum_le_sum ha)), fun x hx => mul_left_cancel₀ hx.ne'
    ((sum_eq_sum_iff_of_le ha).mp (le_antisymm (sum_le_sum ha) hl) x (mem_univ _))⟩

end System

namespace Four

omit [Fintype V] in
theorem pos (h : ∀ i ∈ s, EvenTo 6 (G.deg s i)) (i) (hi : i ∈ s) :
    0 < sys.cost G s (start G s) i := by
  change 0 < P _ (initial (G.deg s i))
  rw [at_initial (h i hi)]
  exact mul_pos (by norm_num) (c_pos ⟨(h i hi).1,(h i hi).2.trans (by decide)⟩)

theorem strict_graph (h : ∀ i ∈ s, EvenTo 6 (G.deg s i)) (hs : s.Nonempty)
    (hn : ∀ w ∈ s, (∀ i ∈ s, G.deg s i ≤ G.deg s w) → ¬ Hex.Complete G (G.block s w)) :
    (G.count s : ℝ) < G.rhs s := by
  have hv : sys.Valid G s (start G s) := fun i hi => ⟨(h i hi).2, mem (h i hi)⟩
  have hb : sys.budget G s (start G s) = G.rhs s * 4^s.card := by
    change (∏ i ∈ s, P (G.deg s i) (initial (G.deg s i))) = _
    rw [prod_congr rfl (fun i hi => at_initial (h i hi)), prod_mul_distrib, prod_const,
      mul_comm, Graph.rhs]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (4:ℝ)^s.card)
  rw [← hb]
  apply lt_of_le_of_lt (majorize h)
  apply (System.bound hv).lt_of_ne
  intro he
  have equal (i) (hi : i ∈ s) (hm : ∀ j ∈ s, G.deg s j ≤ G.deg s i)
      (j) (hj : j ∈ G.N s i) : G.deg s j = G.deg s i := by
    obtain ⟨hj',ha⟩ := G.mem_N.mp hj
    have hp := System.adj_pos hi ha
    have hq := hm j hj'
    by_contra hn
    have ht := (strictRows ⟨G.deg s i, Nat.lt_succ_of_le (h i hi).2⟩ (h i hi)
      (hp.trans_le hq)).1 ⟨G.deg s j,Nat.lt_succ_of_le (h j hj').2⟩ (h j hj') hp (hq.lt_of_ne hn)
    exact (strict ht (pos h i hi) (pos h j hj')).ne
      ((System.tight hv hi hm (pos h) he).1 j hj)
  obtain ⟨v,hv',hm⟩ := s.exists_max_image (G.deg s) hs
  have nc := hn v hv' hm
  unfold Hex.Complete at nc
  push Not at nc
  obtain ⟨i,hi,j,hj,hn,ha⟩ := nc
  have nei {i j} (hi : i ∈ G.block s v) (hj : j ∈ G.block s v)
      (hne : i ≠ j) (ha : ¬G.adj i j) : i ∈ G.N s v := by
    rcases mem_insert.mp hi with rfl|hi
    · rcases mem_insert.mp hj with rfl|hj
      · exact (hne rfl).elim
      exact (ha (G.mem_N.mp hj).2).elim
    exact hi
  have hni := nei hi hj hn ha
  have hnj := nei hj hi hn.symm (fun h => ha (G.sym h))
  have hei := equal v hv' hm i hni
  have hej := equal v hv' hm j hnj
  obtain ⟨hi',hai⟩ := G.mem_N.mp hni
  obtain ⟨hj',haj⟩ := G.mem_N.mp hnj
  have hm' : ∀ k ∈ s, G.deg s k ≤ G.deg s i := by rw [hei]; exact hm
  have he' := (System.tight hv hi' hm' (pos h) he).2 0 (show (0:ℝ) <
    ((initial (G.deg s i)).get 0 : ℝ) by simp [Weight.get, initial])
  have hj'' : j ∈ s.erase i := mem_erase.mpr ⟨hn.symm,hj'⟩
  have hv'' : v ∈ s.erase i := mem_erase.mpr ⟨by rintro rfl; exact G.irr _ hai,hv'⟩
  have hdj : G.deg (s.erase i) j = G.deg s v := by rw [G.deg_erase hi', ite_eq_right ha, hej]
  have hm'' (k) (hk : k ∈ s.erase i) : G.deg (s.erase i) k ≤ G.deg (s.erase i) j := by
    have hk' := hm k (mem_of_mem_erase hk)
    rw [hdj, G.deg_erase hi']
    split <;> omega
  have hp (k) (hk : k ∈ s.erase i) :
      0 < sys.cost G (s.erase i) (sys.next G (start G s) i 0) k := by
    obtain ⟨hk',hk''⟩ := hv.next hi' 0 k hk
    apply lt_of_le_of_ne (sys.nn _ _)
    intro hz
    have ho := zero hk' hk'' hz.symm 0
    simp [System.next,start] at ho
    split at ho <;> simp [sys,pin,initial,Weight.get] at ho
  have heq := (System.tight (hv.next hi' 0) hj'' hm'' hp he').1 v
    (G.mem_N.mpr ⟨hv'',G.sym haj⟩)
  have hdv : G.deg (s.erase i) v = G.deg s v - 1 := by rw [G.deg_erase hi', ite_eq_left (G.sym hai)]
  have hs' := (strictRows ⟨G.deg s v,Nat.lt_succ_of_le (h v hv').2⟩ (h v hv')
    (System.adj_pos hi' (G.sym hai))).2 0
  have hvp := hp v hv''
  simp only [System.cost, System.next, start, G.sym hai, ite_true, hdv] at hvp
  simp only [System.cost, System.next, start, G.sym hai, ha, ite_true, ite_false, hdv, hdj, hej] at heq
  exact (strict hs' (pos h v hv') hvp).ne heq

end Four

/-- Schrijver (22), mixed even degrees through six, including equality. -/
theorem degree_six (h : ∀ i ∈ s, EvenTo 6 (G.deg s i)) : G.Sharp s :=
  Graph.sharp_induction (by decide : 6 ≤ 10) h fun _ => Four.strict_graph

end
end SchrijverEulerianOrientations
