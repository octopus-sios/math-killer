import Conjectures.YiboGaoWeylConvexBalance.Four
import Conjectures.YiboGaoWeylConvexBalance.Onion
import Conjectures.YiboGaoWeylConvexBalance.HeapInterval

/-! # Local restrictions in the two classical diagrams

Read columns from the ordinary end, folding the two D prongs into
column n. Equal column numbers need not mean equal generators there.
-/

namespace YiboGaoWeylConvexBalance.Peaks

open Cuts Ideals CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {n : ℕ} {d : Bool} {l : B → ℕ} {a : List B}


structure Beam (M : CoxeterMatrix B) (l : B → ℕ) (n : ℕ) (d : Bool) : Prop where
  lim : ∀ i, 0 < l i ∧ l i ≤ n
  eq : ∀ i j, l i = l j → (l i < n ∨ d = false) → i = j
  tips : ∀ i j k, l i = n → l j = n → l k = n → i = j ∨ i = k ∨ j = k
  dep : ∀ i j, M i j ≠ 2 ↔ i = j ∨ l i + 1 = l j ∨ l j + 1 = l i
  bond : ∀ i j, l i + 1 = l j → M i j = if l j = n ∧ d = false then 4 else 3

def label (l : B → ℕ) (a : List B) (x : Fin a.length) := l (a.get x)

namespace Beam

variable (h : Beam M l n d) (r : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a))
variable {x y : Fin a.length}

local notation "L" => label l a


include h r fc

lemma right (xy : x < y) (same : L x = L y) (inner : L x < n) :
    ∃ z, x < z ∧ z < y ∧ L z = L x + 1 := by
  induction len : y.val-x.val using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_contra no
    have low (z : Fin a.length) (xz : x < z) (zy : z < y) (dep : M (a.get x) (a.get z) ≠ 2) :
        L z + 1 = L x := by
      rcases (h.dep _ _).mp dep with e|e|e
      · have eql : L x = L z := congrArg l e
        obtain ⟨u,xu,uz,eu⟩ := ih (z.val-x.val) (by omega) xz eql inner rfl
        exact False.elim (no ⟨u,xu,uz.trans zy,eu⟩)
      · exact False.elim (no ⟨z,xz,zy,e.symm⟩)
      · exact e
    have eq := h.eq (a.get x) (a.get y) same (.inl inner)
    have bond (z) (xz : x < z) (zy : z < y) (dep : M (a.get x) (a.get z) ≠ 2) :
        M (a.get x) (a.get z) = 3 := by
      rw [M.symmetric,h.bond _ _ (low _ xz zy dep)]
      exact ite_eq_right (fun e => inner.ne e.1)
    obtain ⟨z,w,xz,zw,wy,ez,ew⟩ := blockers cs r fc xy eq bond
    have hz := low z xz (zw.trans wy) ez
    have hw := low w (xz.trans zw) wy ew
    obtain ⟨u,zu,uw,eu⟩ := ih (w.val-z.val) (by omega) zw (by omega) (by omega) rfl
    have eql : L x = L u := by omega
    obtain ⟨v,xv,vu,ev⟩ := ih (u.val-x.val) (by omega) (xz.trans zu) eql inner rfl
    exact no ⟨v,xv,vu.trans (uw.trans wy),ev⟩

/-- Two occurrences of the same tip need an intervening penultimate
column letter; in D they need two. -/
lemma tip_repeat (xy : x < y) (hx : L x = n) (eq : a.get x = a.get y) :
    (∃ z, x < z ∧ z < y ∧ L z + 1 = n) ∧
    (d = true → ∃ z w, x < z ∧ z < w ∧ w < y ∧ L z + 1 = n ∧ L w + 1 = n) := by
  induction len : y.val-x.val using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases ex : ∃ z, x < z ∧ z < y ∧ a.get x = a.get z
    · obtain ⟨z,xz,zy,e⟩ := ex
      obtain ⟨⟨w,xw,wz,ew⟩,two⟩ := ih (z.val-x.val) (by omega) xz hx e rfl
      refine ⟨⟨w,xw,wz.trans zy,ew⟩,fun d => ?_⟩
      obtain ⟨u,v,xu,uv,vz,eu,ev⟩ := two d
      exact ⟨u,v,xu,uv,vz.trans zy,eu,ev⟩
    have pen (z : Fin a.length) (xz : x < z) (zy : z < y) (dep : M (a.get x) (a.get z) ≠ 2) :
        L z + 1 = n := by
      rcases (h.dep _ _).mp dep with e|e|e
      · exact False.elim (ex ⟨z,xz,zy,e⟩)
      · change L x + 1 = L z at e
        have : L z ≤ n := (h.lim _).2
        omega
      · exact e.trans hx
    obtain ⟨u,xu,uy,eu⟩ := between_equal cs r xy eq
    refine ⟨⟨u,xu,uy,pen u xu uy eu⟩,fun hd => ?_⟩
    obtain ⟨z,w,xz,zw,wy,ez,ew⟩ := blockers cs r fc xy eq (by
      intro z xz zy dep
      rw [M.symmetric,h.bond _ _ ((pen _ xz zy dep).trans hx.symm)]
      simp [hd])
    exact ⟨z,w,xz,zw,wy,pen z xz (zw.trans wy) ez,pen w (xz.trans zw) wy ew⟩

lemma three_tips {z : Fin a.length} (xy : x < y) (yz : y < z)
    (hx : L x = n) (hy : L y = n) (hz : L z = n) (hd : d = true) :
    ∃ u v, x < u ∧ u < v ∧ v < z ∧ L u + 1 = n ∧ L v + 1 = n := by
  rcases h.tips (a.get x) (a.get y) (a.get z) hx hy hz with e|e|e
  · obtain ⟨u,v,xu,uv,vy,a,b⟩ := (h.tip_repeat cs r fc xy hx e).2 hd
    exact ⟨u,v,xu,uv,vy.trans yz,a,b⟩
  · exact (h.tip_repeat cs r fc (xy.trans yz) hx e).2 hd
  · obtain ⟨u,v,yu,uv,vz,a,b⟩ := (h.tip_repeat cs r fc yz hy e).2 hd
    exact ⟨u,v,xy.trans yu,uv,vz,a,b⟩

lemma tip (bad : Miss L n x y) :
    d = true ∧ (∀ z, L z = n → z = x ∨ z = y) ∧ dual (heap M a) x y ≠ true := by
  obtain ⟨xy,lx,ly,none⟩ := bad
  have neq : a.get x ≠ a.get y := by
    intro e
    obtain ⟨z,xz,zy,hz⟩ := (h.tip_repeat cs r fc xy lx e).1
    exact none z xz zy hz
  have hd : d = true := by
    cases e : d
    · exact False.elim (neq (h.eq _ _ (lx.trans ly.symm) (.inr e)))
    · rfl
  refine ⟨hd,?_,?_⟩
  · intro z hz
    by_contra no
    by_cases lt : z < x
    · let A := Finset.univ.filter (fun t => L t = n ∧ t < x)
      have ne : A.Nonempty := ⟨z,by simp [A,hz,lt]⟩
      let t := A.max' ne
      have ⟨ht,tx⟩ := (Finset.mem_filter.mp (A.max'_mem ne)).2
      obtain ⟨u,v,tu,uv,vy,a1,b1⟩ := h.three_tips cs r fc tx xy ht lx ly hd
      obtain ⟨w,uw,wv,hw⟩ := h.right cs r fc uv (by omega)
        (by omega)
      have vx : v ≤ x := le_of_not_gt fun xv => none v xv vy b1
      exact (tu.trans uw).not_ge (A.le_max' w (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hw.trans a1,wv.trans_le vx⟩))
    by_cases gt : y < z
    · let A := Finset.univ.filter (fun t => L t = n ∧ y < t)
      have ne : A.Nonempty := ⟨z,by simp [A,hz,gt]⟩
      have ⟨ht,yt⟩ := (Finset.mem_filter.mp (A.min'_mem ne)).2
      obtain ⟨u,v,xu,uv,vt,a1,b1⟩ := h.three_tips cs r fc xy yt lx ly ht hd
      obtain ⟨w,uw,wv,hw⟩ := h.right cs r fc uv (by omega) (by omega)
      have yu : y ≤ u := le_of_not_gt fun uy => none u xu uy a1
      exact (wv.trans vt).not_ge (A.min'_le w (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hw.trans a1,yu.trans_lt uw⟩))
    obtain ⟨u,v,xu,uv,vy,a1,_⟩ := h.three_tips cs r fc (show x < z by omega)
      (show z < y by omega) lx hz ly hd
    exact none u xu (uv.trans vy) a1
  · intro e
    have dep := (h.dep (a.get x) (a.get y)).mp (of_decide_eq_true (show decide (x < y ∧ M (a.get x) (a.get y) ≠ 2) = true from e)).2
    change a.get x = a.get y ∨ L x + 1 = L y ∨ L y + 1 = L x at dep
    rcases dep with e|e|e
    · exact neq e
    · omega
    · omega

end Beam

end YiboGaoWeylConvexBalance.Peaks
