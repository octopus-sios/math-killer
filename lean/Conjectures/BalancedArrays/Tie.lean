import Conjectures.BalancedArrays.Lift

namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {n : ℕ} {p q : ℝ[X]} {u v : ℕ → ℝ} {a : ℝ}

theorem Initial.matching (hu : Initial p p.natDegree u) (hv : Initial p p.natDegree v)
    (i : ℕ) (hi : i < p.natDegree) : ∃ j < p.natDegree, u i = v j := by
  have he : p.eval₂ Complex.ofRealHom (Complex.ofRealHom (-u i)) = 0 := by
    rw [eval₂_at_apply,hu.root i hi,map_zero]
  rcases hv.other _ he with ⟨j,hj,h⟩|⟨h,_⟩
  · rw [map_neg] at h
    exact ⟨j,hj,Complex.ofReal_injective (neg_injective h)⟩
  omega

theorem Initial.unique (hu : Initial p p.natDegree u) (hv : Initial p p.natDegree v)
    (i : ℕ) (hi : i < p.natDegree) : u i = v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨j,hj,he⟩ := hu.matching hv i hi
    obtain ⟨k,hk,hf⟩ := hv.matching hu i hi
    rcases lt_trichotomy j i with h|rfl|h
    · linarith [ih j h hj,hu.inc j i h hi]
    · exact he
    rcases lt_trichotomy k i with h'|rfl|h'
    · linarith [ih k h' hk,hv.inc k i h' hi]
    · exact hf.symm
    linarith [hv.inc i j h hj,hu.inc i k h' hk]

theorem lift_faces (n : ℕ) (he : Ends p) (hd : p.natDegree ≤ n+1)
    (hu : Initial (raiseP (n+1) p) (raiseP (n+1) p).natDegree u) (a : ℝ) :
    Faces (raiseP (n+1) p) (raiseP (n+1) ((X-C (-a))*p)) u := by
  intro i hi
  have hh := congrArg (eval (-u i)) (lift_step n p)
  simp only [eval_sub,eval_mul,eval_C,eval_X,hu.root i hi,mul_zero,zero_sub,neg_mul,
    neg_neg] at hh
  rw [lift_mul,eval_add,eval_mul,eval_C,hu.root i hi,mul_zero,zero_add,eval_mul,
    eval_C,eval_mul,eval_X,pow_succ]
  have hp' := mul_pos (sq_pos_of_pos (hu.pos i hi)) ((he.lifted hd).deriv_sign hu hi)
  linarith [congrArg (fun z => (-1:ℝ)^i * u i * z) hh]

theorem lift_minor (n : ℕ) (he : Ends q) (hu : Initial q q.natDegree u)
    (hd : q.natDegree ≤ n+1)
    (hv : Initial (raiseP (n+1) q) (raiseP (n+1) q).natDegree v)
    {j : ℕ} (hj : j < q.natDegree) (heq : q = (X-C (-u j))*p)
    (i : ℕ) (hi : i < (raiseP (n+1) q).natDegree) :
    0 < (-1:ℝ)^i * (raiseP (n+1) p).eval (-v i) ∧
    0 < (-1:ℝ)^i * (raiseP n p).eval (-v i) := by
  obtain ⟨hp,hdp,_⟩ := he.remove hu hj heq
  have hd' : p.natDegree ≤ n+1 := by omega
  obtain ⟨H,z,hz⟩ := lift_induct n hp hd'
  have hf := lift_faces n hp.1 hd' hz (u j)
  rw [← heq] at hf
  have hh : (raiseP (n+1) q).natDegree ≤ (raiseP (n+1) p).natDegree+1 := by
    rw [he.lift_deg hd,hp.1.lift_deg hd']; omega
  obtain ⟨w,hw,hs,_⟩ := next_roots H (he.lifted hd) hz hh hf
  have hs' := hs i hi
  rw [hw.unique hv i hi] at hs'
  refine ⟨hs',?_⟩
  have hroot := hv.root i hi
  rw [heq,lift_mul,eval_add,eval_mul,eval_C,eval_mul,eval_C,eval_mul,eval_X] at hroot
  apply pos_of_mul_pos_right _ (mul_pos (show (0:ℝ)<n+1 by positivity) (hv.pos i hi)).le
  linarith [mul_pos (hu.pos j hj) hs',congrArg (fun z => (-1:ℝ)^i * z) hroot]

end
end BalancedArrays
