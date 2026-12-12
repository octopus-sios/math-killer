import Conjectures.YiboGaoWeylConvexBalance.Join

/-! # The cap cannot hide an unbounded arm -/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical



private lemma previous (c : Cap) (k : ℕ) (large : 6 ≤ c.ideals)
    (mem : c.HasCount k) (k1 : k ≠ 1) :
    ∃ j, c.HasCount j ∧ j < k ∧ k ≤ j+2 := by
  have pos : 1 < k := by
    cases c <;> simp only [Cap.ideals,Cap.HasCount] at mem large <;> omega
  have : c.HasCount (k-1) ∨ c.HasCount (k-2) := by
    cases c <;> simp only [Cap.ideals,Cap.HasCount] at mem large ⊢ <;> omega
  rcases this with a|a
  · exact ⟨k-1,a,by omega,by omega⟩
  · exact ⟨k-2,a,by omega,by omega⟩

private lemma budget {c : Cap} {A B F : ℕ} (fpos : 0 < F)
    (small : A + B + F ≤ 8) (large : 6 ≤ c.ideals)
    (gap : ∀ i, c.HasCount i → Outside (A+B+c.ideals*F) (B+i*F)) : False := by
  let N := A+B+c.ideals*F
  have lower : 6*F ≤ c.ideals*F := Nat.mul_le_mul_right _ large
  have strict : 6*F < N := by
    by_contra! h
    have m : c.ideals = 6 := le_antisymm
      (Nat.le_of_mul_le_mul_right (by dsimp [N] at h; omega) fpos) large
    have bad := gap 3 (by cases c <;> simp [Cap.ideals,Cap.HasCount] at * <;> omega)
    unfold Outside at bad
    dsimp [N] at h
    omega
  have high : N < 3*(B+(c.ideals-1)*F) := by
    have e : (c.ideals-1)*F+F = c.ideals*F := by
      rw [← Nat.succ_mul, show (c.ideals-1).succ = c.ideals by omega]
    dsimp [N]; omega
  have low : 3*(B+1*F) < 2*N := by dsimp [N]; omega
  have ex : ∃ i, c.HasCount i ∧ N < 3*(B+i*F) := by
    refine ⟨c.ideals-1,?_,high⟩
    cases c <;> simp only [Cap.HasCount,Cap.ideals] at large ⊢ <;> omega
  let k := Nat.find ex
  have ⟨mem,gt⟩ : c.HasCount k ∧ N < 3*(B+k*F) := Nat.find_spec ex
  have ge : 2*N ≤ 3*(B+k*F) := (gap k mem).resolve_left gt.not_ge
  have k1 : k ≠ 1 := fun e => low.not_ge (e ▸ ge)
  obtain ⟨j,hj,jk,kj⟩ := previous c k large mem k1
  have le : 3*(B+j*F) ≤ N := le_of_not_gt (fun e => Nat.find_min ex (show j < Nat.find ex from jk) ⟨hj,e⟩)
  have := Nat.mul_le_mul_right F kj
  rw [Nat.add_mul] at this
  omega

private lemma walk_card {S : Walls} {q : ℕ} (v : S.Valid q) :
    Fintype.card (Walk S q) ≤ 2^q := by
  induction q with
  | zero =>
    have eq := Walk.sum_front v (fun _ => 1)
    simpa [front] using eq.le
  | succ q ih =>
    have vs : S.Valid q := ⟨v.lo_zero,v.hi_zero,fun t h => v.step_lo t (by omega),
      fun t h => v.step_hi t (by omega),fun t h e => v.wide t h (by omega)⟩
    have h := Fintype.card_le_of_injective _ (Walk.inj (S := S) (q := q))
    rw [Fintype.card_prod,Fintype.card_bool] at h
    rw [pow_succ]
    exact h.trans (Nat.mul_le_mul_right _ (ih vs))

lemma short_cap {S : Walls} {q : ℕ} {c : Cap} (v : S.Valid q)
    (short : q ≤ 3) (free : ∃ p : Walk S q, p.atTime q = c.free)
    (gap : c.Gap S q) : c.ideals < 6 := by
  let A := univ.filter (fun p : Walk S q => p.atTime q < c.free)
  let B := univ.filter (fun p : Walk S q => c.free < p.atTime q)
  let F := univ.filter (fun p : Walk S q => p.atTime q = c.free)
  have sum (u : Row) (a b f : ℕ)
      (lo : ∀ i, i < c.free → u i = a) (hi : ∀ i, c.free < i → u i = b) (mid : u c.free = f) :
      S.front q u = a*A.card + b*B.card + f*F.card := by
    rw [← Walk.sum_front v]
    have rule (p : Walk S q) : u (p.atTime q) =
        (if p.atTime q < c.free then a else 0) +
        (if c.free < p.atTime q then b else 0) +
        (if p.atTime q = c.free then f else 0) := by
      rcases lt_trichotomy (p.atTime q) c.free with l|e|g
      · simp [l,l.not_gt,l.ne,lo _ l]
      · simp [e,mid]
      · simp [g,g.not_gt,g.ne',hi _ g]
    simp only [rule,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,Nat.cast_id,A,B,F]
    rw [mul_comm _ a,mul_comm _ b,mul_comm _ f]
  have total := sum (fun _ => 1) 1 1 1 (by simp) (by simp) rfl
  rw [← Walk.sum_front v] at total
  simp at total
  have small : A.card+B.card+F.card ≤ 8 := by
    rw [← total]
    exact (walk_card v).trans (show 2^q ≤ 2^3 from Nat.pow_le_pow_right (by decide) short)
  obtain ⟨p,hp⟩ := free
  by_contra! large
  apply budget (c := c) (card_pos.mpr (show F.Nonempty from ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩))
    small large
  intro i hi
  have h := gap i hi
  rw [sum c.weight 1 1 c.ideals (fun j l => by simp [Cap.weight,l.ne])
      (fun j l => by simp [Cap.weight,l.ne']) (by simp [Cap.weight]),
    sum (c.member i) 0 1 i (fun j l => by simp [Cap.member,l.ne,l.not_gt])
      (fun j l => by simp [Cap.member,l,l.ne']) (by simp [Cap.member])] at h
  simpa using h

variable {X : Type} [LinearOrder X] [Fintype X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n q : ℕ} {x y : X}


lemma Seam.width (s : Seam E L n d q x y) (hs : Sparse E) :
    n + d.toNat ≤ 5 := by
  let I : Ideal (preE E L q) := ⟨fun z => decide (z.val < x),by
    intro u v e
    simp only [decide_eq_true_eq]
    exact fun h => lt_trans (s.laws.edge u.val v.val e).1 h⟩
  have free : ∃ p : Walk (walls (reg L q)) q, p.atTime q =
      (terminal d n q (offset L q x)).free := by
    refine ⟨s.strip.traceIdeal I,?_⟩
    rw [s.strip.time I le_rfl]
    cases d <;> simp [state,I,offset,terminal,Cap.free]
  have h := s.short hs
  have m := short_cap s.strip.valid h free (s.fibre.gaps hs).2
  cases d <;> simp [terminal,Cap.ideals] at m ⊢ <;> omega

end
end YiboGaoWeylConvexBalance.Peaks
